"""Worst measured/quantum comparison when one of Bob's laws is fixed.
This searches Bob's positive marginal only and eliminates all tangents
and score shapes. For a chosen upper bound on the logarithmic mean
'basic', 'cubic', 'simpson', or 'exact', minimize the Fisher multiplier.
"""
from cqc import *
from check_oblique_states import logmean_inverse
from concurrent.futures import ProcessPoolExecutor
from scipy.linalg import eigh
from scipy.optimize import minimize
import argparse,json
b0=np.array([[1.,-1.,0.],[1.,1.,-2.]])/np.sqrt([[2.],[6.]])
ops=np.stack([a@np.diag(e)@a.conj().T for a in [np.eye(3),fourier(3)] for e in b0])

def coefficient(B,mode,sw=False,detail=False):
    u,U=np.linalg.eigh(B)
    u=u.clip(1.e-18)
    m=(u[:,None]+u)/2
    w=(u[:,None]-u)**2/6
    if mode=='basic':k=w
    elif mode=='cubic':k=w*(2.-2*m)
    elif mode=='resolvent':k=w/(2*m)
    elif mode=='simpson':k=2*(m-np.sqrt(u[:,None]*u))/3
    elif mode=='exact':
        k=m-1./logmean_inverse(u,u[:,None])
    else:raise ValueError(mode)
    k=k.clip(0.)
    A=ops[[2,3,0,1]] if sw else ops
    D=U.conj().T@A@U
    D-=(np.einsum('aii,i->a',D,u).real)[:,None,None]*np.eye(3)
    xy=np.einsum('aij,bji->abij',D,D).real
    V=np.sum(xy*m,axis=(2,3))
    L=np.sum(xy*k,axis=(2,3))
    # V-L is the dual upper Gram, with the second observable as the main score.
    H=V[:2,2:]-L[:2,2:]
    y=L[2:,2:]+1.e-13*np.eye(2)
    W=V[:2,:2]-L[:2,:2]+H@np.linalg.solve(y,H.T)
    z,T=eigh(W,V[:2,:2])
    if detail:
        d=T[:,-1];f=np.linalg.solve(y,H.T@d)
        return dict(coef=1./z[-1],mode=mode,side=int(sw),
                   spec=u.tolist(),D=(b0.T@d).tolist(),F=(b0.T@f).tolist(),
                   p=B.diagonal().real.tolist(),q=(fourier(3).conj().T@B@fourier(3)).diagonal().real.tolist())
    return 1./z[-1]
def beta(v,p):
    if p=='both':
        a=unpack(v,3).ravel()
        u=a-a.mean()
        T=np.diag([1/3]*3).astype(complex)
        for i in range(3):
            T[i,(i+1)%3]=u[i]
            T[(i+1)%3,i]=u[i].conjugate()
        a=np.linalg.eigvalsh(T)[0]
        return np.eye(3)/3+(T-np.eye(3)/3)/(max(1.,1.-3*a)+1.e-9)
    T=unpack(v,3)
    T=T*np.sqrt(np.array(p)/np.sum(abs(T)**2,axis=1).clip(1.e-27))[:,None]
    return .99999999*(T@T.conj().T)+.00000001*np.diag(p)
def run(job):
    k,mode,sw,p=job
    rng=np.random.default_rng(k)
    m=6 if p=='both' else 18
    v=rng.normal(size=m)
    if m==18:
        T=unpack(v,3)
        if k%3==1:
            T[:]=fourier(3)*rng.uniform(.0,1.,3)+.015*T
        if k%3==2:T[:]=T.real+.0001*T
        v=pack(T)
    else:v*=10**rng.uniform(-3.,0.)
    def fn(t):
        b=beta(t,p)
        if sw==2:return max(coefficient(b,mode,i) for i in [False,True])
        return coefficient(b,mode,sw)
    z=minimize(fn,v,method='BFGS',options=dict(maxiter=90,gtol=1.e-7))
    b=beta(z.x,p)
    d=coefficient(b,mode,sw==1,True)
    a=coefficient(b,mode,sw!=1,True)
    return dict(k=k,target=p,sw=sw,objective=z.fun,other=a['coef'],B=save_matrix(b),**d)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=16)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--modes',nargs='+',default=['basic','resolvent','simpson','exact'])
    p.add_argument('--out',default='results/beta-fair.jsonl')
    p.add_argument("--joint",action="store_true")
    arg=p.parse_args()
    with ProcessPoolExecutor(arg.workers) as pool,open(arg.out,'w') as f:
        for law in ([[1/3]*3] if arg.joint else [[1/3]*3,'both']):
            for mode in arg.modes:
                for sw in ([2] if arg.joint else ([0,1] if law!='both' else [0])):
                    d=list(pool.map(run,[(38446+k,mode,sw,law) for k in range(arg.starts)]))
                    for r in d:print(json.dumps(r),file=f,flush=True)
                    y=min(d,key=lambda r:r['objective'])
                    print(law,mode,sw,y['objective'],y['other'],np.round(y['spec'],4),np.round(y['q'],4),flush=True)
