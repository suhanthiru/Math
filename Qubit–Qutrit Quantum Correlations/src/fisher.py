"""Test the elementary resolvent contribution to Alice entropy production."""
import numpy as np
from cqc import X,Z,basis,gram,unpack,pack,info,reduce,tables,save_matrix,random_vec
from scipy.optimize import minimize
import json

def fs(m,t,which=None):
    n=len(m)//2
    u,P=np.linalg.eigh(m)
    u=u.clip(1e-15)
    J=(1+t)*u[:,None]/2+(1-t)*u[None,:]/2
    g=np.zeros_like(m,dtype=complex)
    score=0.
    for z in ([X,Z] if which is None else [which]):
        Q=np.kron(z,np.eye(n))
        D=(Q@m-m@Q)/(2j)
        F=P@((P.conj().T@D@P)/J)@P.conj().T
        score+=np.vdot(F,D).real
        fl=F+F.conj().T
        g+=(fl@Q-Q@fl)/(2j)-((1+t)*(F@F.conj().T)+(1-t)*(F.conj().T@F))/2
    return score,g

def cs(P,t):
    s=P.sum(axis=0)
    x=(P[0]-P[1])/s.clip(1.e-15)
    d=(1-t*t*x*x).clip(1.e-15)
    v=x*x/d
    return s@v, v+2*x/d**2*(np.array([[1.],[-1.]])-x)

def val(m,t):
    n=len(m)//2
    U=basis(2,n)
    a,b=reduce(m)
    u,g=fs(m,t)
    v,d=fs(a,t)
    g-=np.kron(d,np.eye(n))
    u-=v
    for H,A in zip(tables(m),[np.eye(2*n),U]):
        w,h=cs(H,t)
        y,l=cs(H.sum(1,keepdims=True),t)
        u+=y-w
        g+=(A*(l-h).ravel())@A.conj().T
    return u,g

def cost(v,n,t):
    W=unpack(v,2*n)
    u,g=val(gram(W),t)
    n=np.vdot(W,W).real
    d=g@W
    return u,pack(2/n*(d-W*np.vdot(W,d).real/n))
def trial(job):
    seed,n,t,st=job
    rng=np.random.default_rng(seed)
    W=random_vec(rng,(2*n,2*n))
    if seed%3==0:W+=5*np.eye(2*n)
    if seed%3==1:
        u=np.c_[np.eye(n)[:,0],np.ones(n)/np.sqrt(n)]
        V=np.linalg.qr(u)[0];P=np.kron(np.eye(2),V)
        W=P@P.conj().T@W+.001*W
    W/=np.linalg.norm(W)
    s=minimize(cost,pack(W),args=(n,t),method='L-BFGS-B',jac=True,
        options=dict(ftol=5.e-15,gtol=1.e-10,maxiter=st,maxcor=20))
    m=gram(unpack(s.x,2*n))
    return dict(seed=seed,n=n,t=t,score=float(s.fun),rho=save_matrix(m),**info(m))
if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor
    rng=np.random.default_rng(31)
    v=rng.normal(size=72);t=.89;d=rng.normal(size=72)
    print((cost(v+1.e-6*d,3,t)[0]-cost(v-1.e-6*d,3,t)[0])/2e-6,cost(v,3,t)[1]@d,flush=True)
    with ProcessPoolExecutor(4) as pool,open("results/fisher.jsonl","w") as file:
        for n,t,N in [(3,.99,20),(3,.75,20),(3,.45,16),(2,.99,12),(4,.9,10)]:
            r=list(pool.map(trial,[(63120+i,n,t,500) for i in range(N)]))
            for y in r:print(json.dumps(y),file=file,flush=True)
            best=min(r,key=lambda y:y["score"])
            print({k:y for k,y in best.items() if k!='rho'},flush=True)
