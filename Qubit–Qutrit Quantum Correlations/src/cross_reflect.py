"""Can a violation of both crossed tests be reduced by a plane pinching?
Minimise max(B1,B2,G(r)-G(P_j r) for the nine j). This is diagnostic.
"""
import argparse,json
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
from cqc import *
from search import likelihood,logm_pos
from reflections import T,U,logscore,losses
from controls import onplane,crossed
from flow import entropy_slope
K=np.kron
def local_pair(M,N):
    return K(M,np.eye(3))+K(I2,N)
def adj(a):return a.conj().swapaxes(-1,-2)
def pinch(Y,d):
    idx=np.arange(6)//3 if d==2 else np.arange(6)%3
    return Y*(idx[:,None]==idx)
W=np.array([K(fourier(2),np.eye(3)),K(I2,fourier(3))])
def two_cross(y):
    a,b=reduce(y)
    g=-local_pair(logm_pos(a)[0],logm_pos(b)[0])
    for p,V in zip(tables(y),[np.eye(6),U]):
        g-=(V*likelihood(p)[0].ravel())@adj(V)
    z=adj(W)@y@W
    M=logscore(pinch(z,2))+logscore(pinch(z,3))-np.eye(6)*np.log(
        z.diagonal(axis1=1,axis2=2).real.clip(1.e-24))[:,None,:]
    B=g+W@M@adj(W)
    return np.einsum('ijk,kj->i',B,y).real,B
def all_data(y):
    a,b=two_cross(y)
    c,d=losses(y)
    return np.r_[a,c],np.concatenate([b,d])
# Orthonormal basis of the Gibbs subspace.
def generators():
    h=np.array([unit([1.,-1.,0.]),unit([1.,1.,-2.])])
    D=[np.diag(v) for v in h]
    B=D.copy()
    for i in range(3):
        j=(i+1)%3
        e=np.outer(ket(3,i),ket(3,j))
        B.extend([(e+e.T)/np.sqrt(2),1j*(e-e.T)/np.sqrt(2)])
    H=[K(t,np.eye(3))/np.sqrt(6.) for t in [Z,X,Y]]+[K(I2,v)/np.sqrt(2) for v in B]
    H+=[K(Z,t)/np.sqrt(2.) for t in D]+[K(X,fourier(3)@t@adj(fourier(3)))/np.sqrt(2.) for t in D]
    return np.array(H)
basisH=generators()
def parametrise(x):
    if len(x)==15:
        L,V=np.linalg.eigh(np.einsum('i,ijk->jk',x,basisH))
        e=np.exp(L-L.max())
        e=e/e.sum()
        r=(V*e)@adj(V)
        def grad(G):
            d=L[:,None]-L
            w=np.divide(e[:,None]-e,d,where=abs(d)>1.e-8,out=(e[:,None]+e)/2)
            g=V@(w*(adj(V)@G@V))@adj(V)-np.trace(G@r).real*r
            return np.einsum('ijk,kj->i',basisH,g).real
    else:
        u=unpack(x,6)
        r=gram(u)
        def grad(G):
            d=G@u;n=np.vdot(u,u).real
            return pack((2/n)*(d-u*np.vdot(u,d).real/n))
    return r,grad
def cost(x,temp,alpha=1.):
    r,grad=parametrise(x)
    f,g=all_data(r)
    f[:2]*=alpha;g[:2]*=alpha
    p=np.exp(temp*(f-f.max()))
    val=f.max()+np.log(p.sum())/temp
    h=np.einsum('i,ijk->jk',p/p.sum(),g)
    return val,grad(h)
def verify():
    rng=np.random.default_rng(66)
    for m in (72,15):
        x,d=rng.normal(size=(2,m))
        y,_=parametrise(x)
        h=crossed(y)
        f,_=all_data(y)
        if max(abs(f[:2]-np.array([h['crossed1'],h['crossed2']])))>2.e-12:raise ArithmeticError('cross')
        if max(abs(f[2:]-np.array([info(y)['gap']-info((y+t@y@t)/2)['gap'] for t in T])))>3.e-12:raise ArithmeticError('reflection')
        a=1.e-5
        for temp,alpha in [(1.,6.),(40.,1.),(100.,.2)]:
            def c(q):return cost(q,temp,alpha)
            if abs((c(x+a*d)[0]-c(x-a*d)[0])/(2*a)-c(x)[1]@d)>3.e-7:raise ArithmeticError('gradient')
def run(seed):
    rng=np.random.default_rng(seed)
    b=.1+.15*rng.random()
    s=rng.uniform(.1,.38)
    y=onplane(b,s)
    if seed%4<2:
        l,V=np.linalg.eigh(y)
        h=(V*np.log(l.clip(1.e-4)))@adj(V)
        x=np.einsum('ijk,kj->i',basisH,h).real
        x=(.05 if seed%4==0 else .5)*rng.normal(size=15)+x
    else:
        k=rng.integers(4,7)
        l,V=np.linalg.eigh(y)
        w=unit(random_vec(rng,(6,k)))
        if seed%4==2:w=(V*np.sqrt(l.clip(0.)))[:,6-k:]+rng.uniform(.01,.15)*w
        x=pack(unit(w))
    alpha=[1.,10.,80.][seed%3]
    for temp in [100.,1.e4,2.e6,1.e8]:
        v=minimize(cost,x,args=(temp,alpha),jac=True,method='L-BFGS-B',
                   options=dict(ftol=1.e-14,gtol=1.e-9,maxiter=260,maxcor=18))
        x=v.x
    r,_=parametrise(x)
    s,g=all_data(r)
    a,_=reduce(r)
    return dict(seed=seed,mode='gibbs' if len(x)==15 else 'gram',score=max(s),scores=s.tolist(),
             alpha=alpha,alice=[np.trace(a@v).real for v in [Z,X,Y]],x=x.tolist(),**info(r))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=36)
    p.add_argument('--workers',type=int,default=3)
    args=p.parse_args()
    verify()
    with ProcessPoolExecutor(args.workers) as pool,open('results/cross-reflect.jsonl','w') as f:
        for r in pool.map(run,range(93880,93880+args.starts)):
            print(json.dumps(r),file=f,flush=True)
            print(r['seed'],r['mode'],r['score'],r['gap'],r['scores'][:2],flush=True)
