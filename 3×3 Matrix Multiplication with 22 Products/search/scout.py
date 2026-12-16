"""Small deterministic CP search on the matrix multiplication tensor. NumPy only."""
import os
for key in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[key] = "1"
import json
from pathlib import Path
from fractions import Fraction as Q
import itertools as it
import numpy as np

HERE = Path(__file__).resolve().parent
L = np.array(json.loads((HERE.parent / "laderman.json").read_text(encoding="utf-8-sig"))).transpose(1, 0, 2)
T = np.zeros((9,9,9), dtype=np.int64)
for i,j,k in it.product(range(3), repeat=3):
    T[3*i+j,3*j+k,3*i+k] = 1

def cp(x):
    a,b,c = x
    return (a.T @ (b[:,:,None]*c[:,None,:]).reshape(len(a),81)).reshape(9,9,9)

assert np.array_equal(cp(L), T)

def balance(x):
    n = np.linalg.norm(x,axis=2,keepdims=True).clip(min=1e-12)
    return x * (n.prod(axis=0)**(1/3)/n)

def als(x, steps=120):
    """Regularized alternating least squares, with bounded regularization."""
    for _ in range(steps):
        for i in range(3):
            a,b = x[(i+1)%3], x[(i+2)%3]
            mat = (a[:,:,None]*b[:,None,:]).reshape(len(a),81).T
            g = mat.conj().T@mat
            g.flat[::len(g)+1] += 1e-6
            x[i] = np.linalg.solve(g, mat.conj().T @ T.transpose((i+1)%3,(i+2)%3,i).reshape(81,9))
        x = balance(x)
    return x

def jac(x,mask):
    """One column of the Jacobian per allowed factor entry."""
    v,r,i = np.where(mask)
    J = np.zeros((len(i),9,9,9),dtype=x.dtype)
    for k in range(3):
        idx = np.flatnonzero(v==k)
        a,b = x[(k+1)%3,r[idx]], x[(k+2)%3,r[idx]]
        J.transpose(0,k+1,(k+1)%3+1,(k+2)%3+1)[idx,i[idx]] = a[:,:,None]*b[:,None,:]
    return J.reshape(len(i),729).T

def refine(x,mask,steps):
    """Damped Gauss-Newton. Rebalance accepted steps to limit gauge drift."""
    x = balance(x)
    d = cp(x) - T
    cost = np.vdot(d,d).real
    damp = 0.01
    for step in range(steps):
        if cost < 1e-26: break
        J = jac(x,mask)
        g = J.conj().T @ d.ravel()
        H = J.conj().T @ J
        for trial in range(10):
            H.flat[::len(H)+1] += damp
            upd = np.linalg.solve(H, -g)
            H.flat[::len(H)+1] -= damp
            y = x.copy()
            y[mask] += upd
            y = balance(y)
            e = cp(y) - T
            new = np.vdot(e,e).real
            if new < cost:
                delta = cost-new
                pred = np.vdot(upd,damp*upd-g).real
                ratio = delta/max(pred,1e-32)
                damp = max(1e-12,damp*(0.5 if ratio>0.75 else 2 if ratio<0.25 else 1))
                x,d,cost = y,e,new
                if delta < 1e-14*cost: return x
                break
            damp *= 4
        else:
            break
    return x

def rationalize(x,den):
    """Fix one pivot in each of first two factors then approximate in Q or Q(i)."""
    y = x.copy()
    for k in [0,1]:
        piv = y[k,np.arange(y.shape[1]),np.argmax(abs(y[k]),axis=1)][:,None]
        piv = np.where(piv!=0,piv,1)
        y[k] /= piv
        y[2] *= piv
    simple = lambda t: Q(float(t)).limit_denominator(den)
    re = np.vectorize(simple,otypes=[object])(y.real)
    im = np.vectorize(simple,otypes=[object])(y.imag)
    return re, im

def exact_error(re,im):
    """Compute 729 residuals using Python integers after clearing denominators."""
    import math
    Ds = [math.lcm(*(q.denominator for arr in (re[i],im[i]) for q in arr.flat)) for i in range(3)]
    def clear(a):
        return np.array([np.vectorize(lambda q: int(q*d),otypes=[object])(b) for b,d in zip(a,Ds)])
    a,b,c = clear(re)
    d,e,f = clear(im)
    R = cp((a,b,c)) - T.astype(object)*math.prod(Ds)
    I = np.zeros_like(R)
    if im.any():
        R -= cp((a,e,f)) + cp((d,b,f)) + cp((d,e,c))
        I = cp((d,b,c))+cp((a,e,c))+cp((a,b,f))-cp((d,e,f))
    return int(np.count_nonzero((R!=0)|(I!=0)))

def serialize(x):
    return {"re":x.real.transpose(1,0,2).tolist(),"im":x.imag.transpose(1,0,2).tolist()}

def run():
    rng = np.random.default_rng(22333)
    records = []
    best = {}
    def log(family,seed,x):
        err = float(np.linalg.norm(cp(x)-T))
        peak = float(np.linalg.norm(x,axis=2).prod(axis=0).max())
        counts = {}
        for den in (2,4,16):
            re,im = rationalize(x,den)
            counts[den] = exact_error(re,im)
            if counts[den]==0:
                which = f"{family}_{seed}_{den}"
                (HERE/f"verified_{which}.json").write_text(json.dumps(serialize_rational(re,im))+"\n")
        rec = dict(family=family,seed=seed,frobenius=err,peak_term_norm=peak,exact_mismatches=counts)
        records.append(rec)
        if family not in best or err < best[family]["frobenius"]:
            best[family] = {**rec,"factors":serialize(x)}
        print(family,seed,err,peak,counts,flush=True)
    def rand(shape,complex_):
        n = rng.standard_normal(shape)
        return (n + 1j*rng.standard_normal(shape))/np.sqrt(2) if complex_ else n
    for drop in range(23):
        x = np.delete(L,drop,axis=1).astype(float)
        support = x != 0
        x = refine(x+0.05*rand(x.shape,False)*support,support,45)
        log("sparse",drop+1,x)
        x = balance(x+0.06*rand(x.shape,False))
        x = refine(als(x,60),np.ones_like(support),110)
        log("released",drop+1,x)
    for complex_,n in [(False,8),(True,4)]:
        for i in range(n):
            x = rand((3,22,9),complex_)/3
            x = refine(als(x),np.ones(x.shape,bool),160)
            log("complex" if complex_ else "real",i,x)
    # Rounding control at 23 terms, with nontrivial complex gauge.
    x = L.astype(complex)
    x[0] *= 1j
    x[1] *= 2.5
    x[2] /= 2.5j
    assert exact_error(*rationalize(x,2))==0
    (HERE/"scouts.json").write_text(json.dumps({"numpy":np.__version__,"runs":records,"best":best},indent=1)+"\n")

def serialize_rational(re,im):
    return {k:[[[str(t) for t in v] for v in term] for term in x.transpose(1,0,2)] for k,x in [("re",re),("im",im)]}

if __name__ == "__main__":
    run()
