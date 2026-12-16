"""Look for failure of a CP-map spectral-radius bound for the rare limit.
The physical Fourier overlap is c=1/3. Excess of this bound need not violate CQC.
"""
from cqc import *
from rare import model,paulis,settings,lognorm,state
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
from field_global import expmt
from dual_rate import adj
import argparse,json
def radius(v,c=1/3,detail=False):
    t=v[:3];r=np.linalg.norm(t);a=state(t)
    fields=v[3:]
    A=np.einsum('i,ijk->jk',t,paulis)-lognorm(r)*I2
    G=np.kron(A,I2)
    product=[]
    for w,(P,e) in zip(fields,settings(c)):
        m=np.clip(np.vdot(a,P).real,-1+1.e-14,1-1.e-14)
        l=np.arctanh(m);u=lognorm(l+w)-lognorm(l)
        G+=np.kron(w*P-u*I2,proj(e))
        product.append((u,np.tanh(l+w)))
    root,der=expmt(G/2)
    sig=np.array([np.kron(I2,P) for P in (I2,X,Y,Z)])/np.sqrt(2.)
    B=sig@root
    lam,R=np.linalg.eigh(np.einsum('ijk,lkj->il',B,B).real)
    val=lam[-1]
    H=np.einsum('i,ijk->jk',R[:,-1],sig)
    W=der(H@root@H)
    L,K=reduce(W)
    grad=np.r_[np.einsum('ijk,kj->i',paulis,L-a*np.trace(L)).real,0.,0.]
    if r>1.e-8:
        U=t/r
        D=(np.tanh(r)/r)*(np.eye(3)-np.outer(U,U))+(1-np.tanh(r)**2)*np.outer(U,U)
    else:D=np.eye(3)
    for i,(w,(P,e),(u,b)) in enumerate(zip(fields,settings(c),product)):
        mass=np.vdot(e,K@e).real
        grad[:3]-=mass*np.sinh(w)*np.exp(-u)*D[:,[2,0][i]]
        grad[3+i]=np.vdot(W,np.kron(P,proj(e))).real-b*mass
    if detail:
        bet=H[:2,:2]@H[:2,:2]
        g0=np.einsum('ijk,kj->i',paulis,bet).real
        h=np.linalg.norm(g0)
        v0=np.r_[t,np.arctanh(min(1.-1.e-14,h))*g0/max(h,1.e-14),fields]
        lf,y,_,_=model(v0,c,True)
        return val-1,lf
    return 1-val,-grad
def check():
    rng=np.random.default_rng(8291)
    for _ in range(18):
        x,g=rng.normal(size=(2,5));h=1.e-5
        if abs((radius(x+h*g)[0]-radius(x-h*g)[0])/(2*h)-g@radius(x)[1])>1.e-7:
            raise ArithmeticError('gradient')
        a,b=radius(x,detail=True)
        if np.expm1(b)>a+1.e-11:raise ArithmeticError('bound')
def job(arg):
    c,seed=arg
    rng=np.random.default_rng(seed)
    v=rng.normal(size=5)*rng.uniform(.1,1.2)
    if seed%2:v[1]=0.
    if seed%3==1:v[[0,2]]*=.3
    lim=[(-6.,6.)]*3+[(-9.,9.)]*2
    if seed%4>=2:
        for i in [0,2,3,4]:
            p=[.05,.05,.05,.08,.08][i]
            lim[i]=(p,lim[i][1]) if v[i]>=0 else (lim[i][0],-p)
    o=minimize(radius,v,args=(c,),jac=True,method='L-BFGS-B',bounds=lim,
               options=dict(maxiter=270,ftol=1.e-15,gtol=1.e-10,maxcor=14))
    val,sharp=radius(o.x,c,True)
    return dict(c=c,seed=seed,x=o.x.tolist(),score=val,sharp=sharp)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--starts',type=int,default=60)
    a.add_argument('--workers',type=int,default=3)
    opt=a.parse_args()
    check()
    with ProcessPoolExecutor(opt.workers) as pool,open('results/rare-radius.jsonl','w') as f:
        for c in [1/3,.36,.4,.45]:
            r=list(pool.map(job,[(c,67350+i) for i in range(opt.starts)]))
            for y in r:print(json.dumps(y),file=f,flush=True)
            print(c,max(r,key=lambda y:y['score']),flush=True)
