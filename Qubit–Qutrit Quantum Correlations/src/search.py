"""Multistart CQC search in complex Gram coordinates. Always recheck raw G."""
import argparse, json, pathlib
import numpy as np
from scipy.optimize import minimize
from scipy.special import xlogy
from cqc import X,Z,basis,info,pack,unpack,gram,random_vec,save_matrix,reduce

def logm_pos(a):
    w,u = np.linalg.eigh(a)
    # Bound the gradient only at singular points. Use 0 log 0 in the value.
    return (u*np.log(np.maximum(w,1.e-30)))@u.conj().T, float(-xlogy(w.clip(0),w.clip(0)).sum())

def likelihood(table):
    rows,cols = table.sum(1,keepdims=True),table.sum(0,keepdims=True)
    s = np.log(np.maximum(table,1.e-30))-np.log(np.maximum(rows*cols,1.e-30))
    return s,np.sum(s*table)

def grad(v,n,weight=1.,target=0.,bias=0.,balance=0.):
    """Gradient of weight*IQ-Iq-Ir plus soft constraints. Homogeneous factor map."""
    w = unpack(v,2*n)
    den = np.vdot(w,w).real
    r = (w@w.conj().T)/den
    a,b = reduce(r)
    la,sa=logm_pos(a)
    lb,sb=logm_pos(b)
    lr,sr=logm_pos(r)
    U=basis(2,n)
    p=(np.abs(w)**2).sum(1).reshape(2,n)/den
    t=(np.abs(U.conj().T@w)**2).sum(1).reshape(2,n)/den
    qp,iq=likelihood(p)
    rp,ir=likelihood(t)
    quant=sa+sb-sr
    cost=weight*quant-iq-ir
    gq=gr=-1.
    gquant=weight
    if quant < target:
        cost+=12*(quant-target)**2
        gquant+=24*(quant-target)
    if balance and min(iq,ir)<balance:
        cost+=40*(min(iq,ir)-balance)**2
        if iq<=ir:
            gq+=80*(iq-balance)
        else:
            gr+=80*(ir-balance)
    ga=-gquant*la
    if bias:
        for D in (X,Z):
            z=np.trace(D@a).real
            if abs(z)<bias:
                cost+=2*(abs(z)-bias)**2
                ga=ga+4*(abs(z)-bias)*np.sign(z)*D
    g=gquant*(lr-np.kron(np.eye(2),lb))+np.kron(ga,np.eye(n))
    g+=np.diag(gq*qp.ravel())+(U*(gr*rp.ravel()))@U.conj().T
    y=g@w
    return cost, pack(2*(y-w*(np.vdot(w,y).real/den))/den)

def run_one(args,save_factor=False):
    n,k,seed,method,steps=args
    rng=np.random.default_rng(seed)
    opts={'free':(1.,0.,0.,0.),'biased':(1.,.08,.18,.008),
          'strong':(1.,.30,.32,.04),'weak':(1.,.005,.08,.0006),
          'both':(1.,0.,.06,.002),'push':(.985,0.,.09,.004)}[method]
    w=random_vec(rng,(2*n,k))
    if seed%3==0:
        w[:,0] = np.kron([1.,rng.uniform(.1,.75)],random_vec(rng,(n,)))
        w[:,1] = np.kron([1.,-rng.uniform(0.,2.)],random_vec(rng,(n,)))
        w[:,2:]*=rng.uniform(.03,.3)
    if seed%3==1:
        w *= np.exp(rng.uniform(-3.,0.,size=k))
    w/=np.linalg.norm(w)
    out=minimize(grad,pack(w),args=(n,*opts),method='L-BFGS-B',jac=True,
                 options=dict(maxiter=steps,ftol=3e-15,gtol=1e-11,maxcor=20))
    optimized=unpack(out.x,2*n)
    r=gram(optimized)
    a,b=reduce(r)
    record=dict(n=n,rank_cap=k,seed=seed,method=method,steps=out.nit,success=bool(out.success),
                cost=float(out.fun),**info(r),x=float(np.trace(X@a).real),z=float(np.trace(Z@a).real),
                ev=np.linalg.eigvalsh(r).tolist(),rho=save_matrix(r))
    if save_factor:
        record['factor']=save_matrix(optimized)
    return record

def run():
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=3)
    p.add_argument('--ranks',nargs='+',type=int,default=[2,3,4,5,6])
    p.add_argument('--modes',nargs='+',default=['free','biased','strong','weak','both','push'])
    p.add_argument('--seed',type=int,default=260814806)
    p.add_argument('--starts',type=int,default=18)
    p.add_argument('--steps',type=int,default=550)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--out',default='results/gram.jsonl')
    a=p.parse_args()
    jobs=[(a.n,k,a.seed+1000000*a.n+10000*k+500*i+j,mode,a.steps)
          for i,mode in enumerate(a.modes) for k in a.ranks for j in range(a.starts)]
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(a.workers) as ex, pathlib.Path(a.out).open('w') as f:
        for l,r in enumerate(ex.map(run_one,jobs)):
            print(json.dumps(r),file=f,flush=True)
            if (l+1)%a.starts==0 or r['gap']<-1.e-9:
                print(l+1,r['method'],r['rank_cap'],r['gap'],r['quant'],r['seed'],flush=True)

if __name__=='__main__':
    run()
