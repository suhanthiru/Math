"""Replay primary endpoints and measure scatter inside and outside the class-mean span."""
from experiment import (setup, batches, Optimizer, LABELS, N, K, ROOT, gradient,
                        forward, unpack, score, digest, save_csv)
from summarize import read
from concurrent.futures import ProcessPoolExecutor
import numpy as np

def decompose(job):
    seed,arm = int(job['seed']),job['arm']
    x,theta,stream,_ = setup(seed)
    opt = Optimizer(theta,arm,.01)
    order = batches(stream,16)
    first = int(job['first'])
    rows = []
    for t in range(4001):
        if t in (first,4000):
            h,z = forward(theta,x)
            mu = np.stack([h[LABELS==y].mean(0) for y in range(K)])
            sw = np.cov((h-mu[LABELS]).T,bias=True)
            sb = np.cov(mu.T,bias=True)
            vals,V = np.linalg.eigh(sb)
            span = V[:, -(K-1):]
            assert vals[-K+1] > 1e-9
            along = np.trace(span.T@sw@span)
            other = np.trace(sw)-along
            nc1 = np.trace(sw@np.linalg.pinv(sb, rcond=1e-14))/K
            ce,err = score(z)
            assert err==0
            R = np.trace(sw)/np.trace(sb)
            if t==4000:
                np.testing.assert_allclose([R,nc1,ce],[job['R'],job['NC1'],job['ce']],rtol=1e-10)
                assert digest(theta)==job['final']
            rows.append(dict(seed=seed,arm=arm,t=t,ce=ce,R=R,NC1=nc1,within=np.trace(sw),
                             between=np.trace(sb),parallel=along/np.trace(sb),
                             orthogonal=other/np.trace(sb),fraction_outside=other/np.trace(sw),
                             smallest=vals[1-K],largest=vals[-1]))
        if t<4000:
            idx = next(order)
            theta = opt.step(theta,gradient(theta,x[idx],LABELS[idx]))
    return rows

def main():
    runs = [r for r in read('base','runs') if r['lr']==.01]
    with ProcessPoolExecutor(max_workers=4) as pool:
        data = [v for pair in pool.map(decompose,runs) for v in pair]
    save_csv(ROOT/'tables'/'decomposition.csv',data)
    print(len(runs),'primary parameter digests matched. Independent covariance calculation passed.')
    for arm in ('AD','SC','SD','AC'):
        rows = [v for v in data if v['arm']==arm and v['t']==4000]
        print(arm,*[np.median([v[key] for v in rows]) for key in ('parallel','orthogonal','fraction_outside')])

if __name__=='__main__':
    main()
