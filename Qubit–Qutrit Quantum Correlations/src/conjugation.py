"""Challenge extensions of the reflection lifting criterion. The marginal
is parametrized as S^2, the joint state through a rectangular isometry.
"""
from parity_cross import *
import math
J0=np.eye(3)[[0,2,1]]
def sym(X,kind):
    if kind=='real':return .5*(X+X.conj())
    a=.5*(X+U[0]@X@U[0])
    if kind=='even':return a
    return a.real.astype(complex)
s=np.sqrt(.5)
C=np.array([[1.,0.,0.],[0.,s,s],[0.,s,-s]])
H=np.stack([np.diag(r) for r in np.eye(3)]+[np.array([[0.,s,0.],[s,0.,0.],[0.,0.,0.]]),
                     np.array([[0.,1j*s,0.],[-1j*s,0.,0.],[0.,0.,0.]])])
H=C@H@C.T
def state(v,nroot=4):
    z=unpack(v[:72],3)
    a=v[72:72+nroot]
    f=np.linalg.norm(a);a=a/f
    S=np.einsum('i,ijk->jk',a,H[:nroot])
    d,B=np.linalg.eigh(z@adj(z))
    t=np.sqrt(d.clip(1.e-16))
    w=(B/t)@adj(B)
    Q=w@z
    V=(S@Q).reshape(3,2,6).transpose(1,0,2).reshape(6,6)
    r=V@adj(V)
    def pull(G):
        dS=(2*G@V).reshape(2,3,6).transpose(1,0,2).reshape(3,12)
        dA=np.einsum('ijk,kj->i',H[:nroot],Q@adj(dS)).real
        dQ=S@dS
        dT=w@dQ@adj(Q)
        dT=B@((adj(B)@(dT+adj(dT))@B)/(t[:,None]+t))@adj(B)
        return np.r_[pack(w@dQ-dT@z),(dA-(dA@a)*a)/f]
    return r,pull
def fun(v,kind,nroot,detail=False):
    y,pull=state(v,nroot)
    z=sym(y,kind)
    _,d=refH(y);_,g=refH(z)
    K=d-sym(g,kind)
    if detail:
        a,b=reduce(y)
        return dict(value=np.vdot(y,K).real,base=info(z)['gap'],symerr=np.linalg.norm(y-z),
            x=np.vdot(a,X).real,z=np.vdot(a,Z).real,y=np.vdot(a,Y).real,
            beta=save_matrix(b),rho=save_matrix(y),**crossed(y))
    return np.vdot(y,K).real,pull(K)
def test():
    rng=np.random.default_rng(1411)
    for kind,k in [('both',4),('real',4),('even',4),('both',5),('even',5)]:
        for _ in range(3):
            v,u=rng.normal(size=(2,72+k))
            f=lambda v:fun(v,kind,k)
            eps=2.e-6
            g=(f(v+eps*u)[0]-f(v-eps*u)[0])/(2*eps)
            if abs(f(v)[1]@u-g)>1.e-6:raise ArithmeticError('gradient')
            y,_=state(v,k)
            if abs(f(v)[0]-(info(y)['gap']-info(sym(y,kind))['gap']))>1.e-12:raise ArithmeticError('gap')
    print('gradient and gap checks passed',flush=True)
def trial(job):
    k,kind,h=job
    rng=np.random.default_rng(k)
    a=rng.normal(size=h)
    if k%2:
        a[:3]=np.array([.5,.5,rng.uniform(0.,1.)]);a[3:]*=.1
    z=random_vec(rng,(3,12))
    if k%4 in (1,2):
        u=rng.normal(size=3)
        b=.48*u/np.hypot(np.linalg.norm(u),.1)
        y=bloch(*b)
        z=.2*z+np.kron(y,np.eye(3)).reshape(2,3,6).transpose(1,0,2).reshape(3,12)
    v=np.r_[pack(z/np.linalg.norm(z)),a/np.linalg.norm(a)]
    o=minimize(fun,v,jac=True,args=(kind,h),method='L-BFGS-B',
        options=dict(ftol=3.e-14,maxiter=330,gtol=1.e-9,maxcor=32))
    return dict(k=k,kind=kind,h=h,nit=o.nit,**fun(o.x,kind,h,True))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=24)
    p.add_argument('--workers',type=int,default=4)
    a=p.parse_args();test()
    with ProcessPoolExecutor(a.workers) as pool,open('results/conjugation.jsonl','w') as f:
        for kind,h in [('both',4),('even',4),('real',4),('even',5)]:
            g=list(pool.map(trial,[(54158+k,kind,h) for k in range(a.starts)]))
            for v in g:print(json.dumps(v),file=f,flush=True)
            print(kind,h,sum(v['value']<-1.e-8 for v in g),
                  {k:v for k,v in min(g,key=lambda r:r['value']).items() if k not in ['rho','beta']},flush=True)
