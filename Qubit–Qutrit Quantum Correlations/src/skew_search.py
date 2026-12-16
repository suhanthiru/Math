"""Compare complementary covariances with local skew information."""
from cqc import *
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import json
E=fourier(3)
base=np.stack([np.array([1.,-.5,-.5]), np.array([0.,1.,-1.])*np.sqrt(.75)])

def evaluate(v,mode):
    B=gram(unpack(v[2:],3))
    p,U=np.linalg.eigh(B)
    p=p.clip(1.e-20)
    pp=p[:,None]+p
    t=(p[:,None]-p)/pp
    d=np.stack((np.cos(v[:2]),np.sin(v[:2])),axis=1)@base
    T=np.array([np.diag(d[0]),(E*d[1])@E.conj().T])
    R=U.conj().T@T@U
    R-=np.einsum('kij,ji->k',R,np.diag(p)).real[:,None,None]*np.eye(3)
    norm=np.sqrt((np.abs(R)**2*(pp/2)).sum((1,2)))
    R/=norm[:,None,None]
    c=np.sum(R[0]*R[1].conj()*p[:,None])
    if mode=='SLD':
        k=t*t
    elif mode=='WY':
        k=1-2*np.sqrt(np.outer(p,p))/pp
    elif mode=='KM':
        u,vv=np.log(p)[:,None]-np.log(p),t*2
        k=1-np.divide(vv,u,out=np.ones_like(u),where=np.abs(u)>1.e-8)
    else:raise ValueError(mode)
    a,b=np.sum(np.abs(R)**2*(pp*k/2),axis=(1,2))
    return c.real,c.imag,a,b,p
def solve(job):
    mode,target,seed=job
    def loss(v):
        c,ci,a,b,_=evaluate(v,mode)
        return target*(a+b)-c*c
    v=random_vec(np.random.default_rng(seed),20).real
    out=minimize(loss,v,method='L-BFGS-B',options={'maxiter':240,'ftol':1.e-13})
    c,ci,a,b,p=evaluate(out.x,mode)
    return dict(mode=mode,target=target,seed=seed,score=-float(out.fun),
                c=c,ci=ci,kd=a,kf=b,p=p.tolist(),v=out.x.tolist())
if __name__=='__main__':
    with ProcessPoolExecutor(4) as e,open('results/skew.jsonl','w') as f:
        for mode,target in [('SLD',1/3),('SLD',4/9),('SLD',1/2),('KM',.85),('KM',1.),('WY',.7)]:
            r=list(e.map(solve,[(mode,target,i+4356) for i in range(20)]))
            for a in r:print(json.dumps(a),file=f)
            f.flush()
            m=max(r,key=lambda h:h['score'])
            print({k:v for k,v in m.items() if k!='v'},flush=True)
