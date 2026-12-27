"""Paired ReLU experiments. No downloads. Run from this directory."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import argparse
import csv
import hashlib
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
ARMS = { # family, placement, coefficient
    'S0': ('sgd', 'none', 0.), 'SC': ('sgd', 'coupled', .001),
    'SD': ('sgd', 'decoupled', .001), 'SD10': ('sgd', 'decoupled', .01),
    'A0': ('adam', 'none', 0.), 'AC': ('adam', 'coupled', .001),
    'AD': ('adam', 'decoupled', .001), 'AD10': ('adam', 'decoupled', .01),
}
TARGETS = (.1, .03, .01, .003)
K, N, WIDTH = 4, 64, 64
C = np.eye(K) - 1/K
LABELS = np.repeat(np.arange(K), N//K)
GRID = (0, 1, 2, 5, 10, 20, 30, 50, 75, 100, 150, 200, 300, 400, 500,
        750, 1000, 1250, 1500, 1750, 2000, 2500, 3000, 3500, 4000,
        5000, 6000, 8000, 10000, 12000, 16000, 20000, 24000, 32000, 40000)

def setup(seed, dim=96, noise=.35):
    data, init, shuffle, branch = np.random.SeedSequence(seed).spawn(4)
    x = np.eye(K, dim)[LABELS] + noise*np.random.default_rng(data).normal(size=(N, dim))
    rng = np.random.default_rng(init)
    a = rng.normal(size=(dim, WIDTH))*np.sqrt(2/dim)
    w = rng.normal(size=(WIDTH, K))/np.sqrt(WIDTH)
    return x, np.concatenate([a.ravel(), w.ravel()]), shuffle, branch

@lru_cache(maxsize=1)
def digits_data():
    return np.loadtxt(ROOT/'data'/'optdigits.tra', delimiter=',', dtype=int)

def digits_sample(seed):
    rng = np.random.default_rng(np.random.SeedSequence(seed).spawn(1)[0])
    data = digits_data()
    labels = rng.choice(10,size=K,replace=False)
    idx = np.concatenate([rng.choice(np.flatnonzero(data[:,-1]==y),size=N//K,replace=False)
                          for y in labels])
    x = data[idx,:-1]/16.
    return x-x.mean(0), labels, idx

def unpack(theta):
    # The classifier is stored transposed, so each column is a class.
    return theta[:-WIDTH*K].reshape(-1, WIDTH), theta[-WIDTH*K:].reshape(WIDTH, K)

def forward(theta, x):
    a, w = unpack(theta)
    h = np.maximum(x @ a, 0)
    return h, h @ w

def gradient(theta, x, y):
    h, z = forward(theta, x)
    z -= z.max(1, keepdims=True)
    p = np.exp(z)
    p /= p.sum(1, keepdims=True)
    p[np.arange(len(y)), y] -= 1
    p /= len(y)
    da = x.T @ ((p @ unpack(theta)[1].T)*(h > 0))
    return np.concatenate((da.ravel(), (h.T @ p).ravel()))

def score(z, y=LABELS):
    gap = z - z[np.arange(len(y)), y, None]
    gap[np.arange(len(y)), y] = -np.inf
    # Strict interpolation. Ties count as failures.
    misses = int(np.count_nonzero(gap.max(1) >= 0))
    top = np.maximum(0, gap.max(1))
    ce = top + np.log(np.exp(-top) + np.exp(gap - top[:, None]).sum(1)) if top.any() else np.log1p(np.exp(gap).sum(1))
    return float(ce.mean()), misses

def geometry(h, w):
    k = w.shape[1]
    grouped = h.reshape(k, -1, h.shape[1])
    means = grouped.mean(axis=1)
    e = (grouped - means[:,None,:]).reshape(h.shape)
    m = means - means.mean(0)
    within, between = (e*e).sum()/len(h), (m*m).sum()/k
    gram = m @ m.T
    target = (np.eye(k)-1/k)/np.sqrt(k-1)
    norm = np.linalg.norm
    _, sv, vt = np.linalg.svd(m, full_matrices=False)
    keep = sv > sv[0]*1e-7
    # Sb eigenvalues s^2/K. Drop numerical null space with rtol 1e-14 on Sb.
    nc1 = (((e @ vt[keep].T)/sv[keep])**2).sum()/len(h)
    wc = w - w.mean(axis=1, keepdims=True)
    def distance(a,b):
        return norm(a/norm(a)-b/norm(b)) if norm(a)*norm(b)>0 else np.nan
    return dict(within=within, between=between, R=within/between if between else np.nan,
                NC1=nc1, rank=int(keep.sum()), D=distance(gram,target),
                rowsum=norm(w.sum(1)), shift=norm(w-wc)/norm(w) if norm(w) else np.nan,
                dual=distance(w,m.T), centered_dual=distance(wc,m.T))

class Optimizer:
    def __init__(self, theta, arm, lr, b1=.9, b2=.999, eps=1e-8):
        self.family, self.placement, self.wd = ARMS[arm]
        self.lr, self.b1, self.b2, self.eps = lr, b1, b2, eps
        self.t = 0
        self.m, self.v = np.zeros_like(theta), np.zeros_like(theta)

    def step(self, theta, g):
        self.t += 1
        if self.placement == 'coupled':
            g = g + self.wd*theta
        self.m *= self.b1
        if self.family == 'adam':
            self.m += (1-self.b1)*g
            self.v *= self.b2
            self.v += (1-self.b2)*g*g
            direction = (self.m/(1-self.b1**self.t))/(np.sqrt(self.v/(1-self.b2**self.t)) + self.eps)
        else:
            self.m += g
            direction = self.m
        scale = 1-self.lr*self.wd if self.placement == 'decoupled' else 1.
        return scale*theta - self.lr*direction

def batches(stream, bs):
    rng = np.random.default_rng(stream)
    while True:
        yield from rng.permutation(N).reshape(-1,bs)

def digest(*arrays):
    h = hashlib.sha256()
    for a in arrays:
        h.update(a.tobytes())
    return h.hexdigest()[:20]

def common_start(x, initial, stream, bs=16):
    theta = initial.copy()
    opt = Optimizer(theta,'S0',.01)
    for t, idx in enumerate(batches(stream,bs)):
        if score(forward(theta,x)[1])[1] == 0:
            return theta, t
        theta = opt.step(theta, gradient(theta,x[idx],LABELS[idx]))
        if t >= 3999:
            raise RuntimeError("No common start")

def log_fraction(lo_step_loss, hi_step_loss, target):
    if lo_step_loss >= target >= hi_step_loss > 0 and lo_step_loss > hi_step_loss:
        return np.log(lo_step_loss/target)/np.log(lo_step_loss/hi_step_loss)
    return None

def run(job):
    suite, seed, arm, lr, steps, dim, noise, bs, fork = job
    x, theta, stream, branch = setup(seed,dim,noise)
    if suite == 'digits':
        x = digits_sample(seed)[0]
    warm = 0
    if fork:
        theta, warm = common_start(x,theta,stream)
        stream = branch
    opt = Optimizer(theta,arm,lr)
    if suite == 'calibrated':
        opt.wd = .00001/lr
    family, placement, wd = opt.family, opt.placement, opt.wd
    meta = dict(suite=suite,seed=seed,arm=arm,lr=lr,steps=steps,dim=dim,noise=noise,
                batch=bs,warm=warm,family=family,placement=placement,wd=wd,
                initial=digest(x,theta))
    grid = set(GRID)
    grid.add(steps)
    first, last_bad, relapses = None,-1,0
    records, matches, remaining = [], [], set(TARGETS)
    order = batches(stream,bs)
    prev_bad, prev_loss = N, np.inf
    trace = np.empty((steps+1,2))
    for t in range(steps+1):
        h,z = forward(theta,x)
        loss,bad = score(z)
        trace[t] = loss,bad
        if bad:
            last_bad = t
            if not prev_bad and t:
                relapses += 1
        elif first is None:
            first = t
            grid.update(t+u for u in GRID)
        if t in grid:
            records.append(dict(**meta,t=t,ce=loss,errors=bad,**geometry(h,unpack(theta)[1])))
        if remaining and not bad and not prev_bad:
            for target in sorted(remaining,reverse=True):
                frac = log_fraction(prev_loss,loss,target)
                if frac is None:
                    continue
                left = geometry(forward(prev_theta,x)[0],unpack(prev_theta)[1])
                right = geometry(h,unpack(theta)[1])
                values = {key: (1-frac)*left[key] + frac*right[key] for key in left if key!='rank'}
                matches.append(dict(**meta,target=target,t0=t-1,t1=t,ce0=prev_loss,ce1=loss,
                                    frac=frac,**values,R0=left['R'],R1=right['R'],D0=left['D'],D1=right['D']))
                remaining.remove(target)
        if t == steps:
            break
        prev_theta, prev_loss, prev_bad = theta,loss,bad
        idx = next(order)
        theta = opt.step(theta, gradient(theta,x[idx],LABELS[idx]))
    if not np.isfinite(trace).all():
        raise ValueError(meta)
    end = dict(**records[-1],first=first,stable=last_bad+1 if last_bad<steps else None,
               relapses=relapses,final=digest(theta))
    if suite=='fresh':
        means = h.reshape(K,-1,WIDTH).mean(1)
        centered = means-means.mean(0)
        basis = np.linalg.svd(centered,full_matrices=False)[2][:K-1]
        residual = h-means[LABELS]
        parallel = np.linalg.norm(residual@basis.T)**2/(N*end['between'])
        end.update(parallel=parallel,orthogonal=end['R']-parallel)
    return records,matches,end,trace

def jobs(suite):
    for seed in range(20):
        for lr in ((.01,.003,.03) if suite=='base' else (.01,)):
            for arm in ARMS:
                cfg = dict(base=(4000,96,.35,16,False),
                           fork=(4000,96,.35,16,True),
                           digits=(4000,64,0.,16,False),
                           low=(4000,24,.35,16,False),
                           full=(4000,96,.35,64,False),
                           long=(40000,96,.35,16,False))[suite]
                yield (suite,seed,arm,lr,*cfg)

def save_csv(path, rows):
    if not rows:
        return
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('w', newline='', encoding='utf8') as f:
        writer = csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

def execute(suite, workers, limit=None):
    directory = ROOT/'logs'/suite
    directory.mkdir(parents=True,exist_ok=True)
    todo = list(jobs(suite))[:limit]
    if suite=='digits':
        samples = []
        for seed in range(20):
            _,labels,idx = digits_sample(seed)
            samples.extend(dict(seed=seed,label=y,digit=labels[y],index=i) for y,i in zip(LABELS,idx))
        save_csv(directory/'samples.csv',samples)
    records,matches,ends,traces = [],[],[],[]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i,(rows,matched,end,trace) in enumerate(pool.map(run,todo),1):
            records.extend(rows)
            matches.extend(matched)
            ends.append(end)
            traces.append(trace)
            if i%40==0 or i==len(todo):
                print(suite,i,'/',len(todo),flush=True)
    save_csv(directory/'metrics.csv',records)
    save_csv(directory/'crossings.csv',matches)
    save_csv(directory/'runs.csv',ends)
    # Same ordering as runs.csv. Every update, including initialization.
    stacked = np.stack(traces)
    np.savez_compressed(directory/'training.npz',ce=stacked[:,:,0],errors=stacked[:,:,1].astype('uint8'))

if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('suites', nargs='+', choices=['base','fork','low','full','long','digits'])
    ap.add_argument('--workers',type=int,default=4)
    args = ap.parse_args()
    for suite in args.suites:
        execute(suite,args.workers)
