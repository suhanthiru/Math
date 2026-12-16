"""Search for monotonicity along local dephasing curves. Experiment only."""
import numpy as np
from scipy.optimize import minimize
from cqc import gram,pack,unpack,basis,reduce,info,save_matrix,random_vec
import json,argparse
def entropy_slope(Y,dY):
    w,E=np.linalg.eigh(Y)
    w=w.clip(1.e-14)
    L=np.log(w)
    logY=(E*L)@E.conj().T
    D=w[:,None]-w
    A=np.divide(L[:,None]-L,D,out=2/(w[:,None]+w),where=np.abs(D)>1e-10*(w[:,None]+w))
    return np.vdot(dY,logY).real, logY, E@(A*(E.conj().T@dY@E))@E.conj().T
def classical_slope(P,dP):
    def deriv(a,da):
        a=a.clip(1.e-14)
        return np.log(a),da/a
    L,L1=deriv(P,dP)
    for j in [0,1]:
        x,y=deriv(P.sum(j,keepdims=True),dP.sum(j,keepdims=True))
        L-=x;L1-=y
    return (L*dP).sum(),L,L1
def calc(Y,mask):
    n=len(Y)//2
    U=basis(2,n)
    if isinstance(mask,str):
        m=filt(n,1.)
        a,g=calc(Y,m)
        b,h=calc(U.conj().T@Y@U,m)
        if mask=="alice":return (a+b)*.5,(g+U@h@U.conj().T)*.5
        if mask=="both":return (a,g) if a>b else (b,U@h@U.conj().T)
    dY=mask*Y
    a,b=reduce(Y);da,db=reduce(dY)
    cost,g,h=entropy_slope(Y,dY)
    for j,(m,dm) in enumerate([(a,da),(b,db)]):
        c,L,K=entropy_slope(m,dm)
        lift=lambda A: np.kron(np.eye(2),A) if j else np.kron(A,np.eye(n))
        cost-=c;g-=lift(L);h-=lift(K)
    diag=lambda A: ((U.conj().T@A@U).diagonal().real).reshape(2,n)
    c,L,K=classical_slope(diag(Y),diag(dY))
    cost-=c;g-=(U*L.ravel())@U.conj().T;h-=(U*K.ravel())@U.conj().T
    return cost,h+g*mask
def filt(n,w):
    a,b=np.divmod(np.arange(2*n),n)
    return w*(a[:,None]!=a)+(1.-w)*(b[:,None]!=b)
def costgrad(x,mask):
    W=unpack(x,round(np.sqrt(len(x)/2)) if isinstance(mask,str) else len(mask))
    c,d=calc(gram(W),mask)
    g=d@W
    n=np.vdot(W,W).real
    return c,pack(2/n*(g-W*np.vdot(W,g).real/n))
def trial(job):
    seed,n,w,st=job
    rng=np.random.default_rng(seed)
    mask=filt(n,w) if not isinstance(w,str) else w
    W=random_vec(rng,(2*n,2*n))
    if seed%2: W+=5*np.eye(2*n)
    W/=np.linalg.norm(W)
    s=minimize(costgrad,pack(W),jac=True,args=(mask,),method="L-BFGS-B",options={"ftol":1.e-14,"maxiter":st,"gtol":1.e-10,"maxcor":20})
    rho=gram(unpack(s.x,2*n))
    return dict(seed=seed,w=w,n=n,score=float(s.fun),sa=calc(rho,filt(n,1.))[0],
          sb=calc(rho,filt(n,0.))[0],rho=save_matrix(rho),**info(rho))
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(4) as pool,open("results/flow.jsonl","w") as f:
        for n,w,N in [(3,.5,15),(3,.8,10),(3,.2,10),(2,.5,6),(4,.5,6)]:
            r=list(pool.map(trial,[(26845+i,n,w,500) for i in range(N)]))
            for y in r:print(json.dumps(y),file=f)
            best=min(r,key=lambda y:y["score"])
            print({k:y for k,y in best.items() if k!='rho'},flush=True)
