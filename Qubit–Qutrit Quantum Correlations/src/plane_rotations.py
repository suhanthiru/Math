"""Two effective qubits on a complementary qutrit plane, symmetry-restricted.
Search auxiliary crossed bounds and optimize the true gap independently.
The angles are in the XZ plane unless noted.
"""
from cqc import *
import argparse,json
from scipy.optimize import minimize
from scipy.special import softmax,entr
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
def h(x):
    return entr(((1+x)/2).clip(0,1))+entr(((1-x)/2).clip(0,1))
def J(x,y,v):
    return h(x)-.5*((1+y)*h((x+v)/(1+y).clip(1.e-20))+(1-y)*h((x-v)/(1-y).clip(1.e-20)))
def chi(x,y,u,z,v):
    a=y*z
    return h(x)-.5*((1+a)*h(np.hypot(x+u*z,v)/(1+a).clip(1e-20))+
                     (1-a)*h(np.hypot(x-u*z,v)/(1-a).clip(1e-20)))
def params(v):
    v=np.asarray(v)
    pp=softmax(v[:4],axis=0)
    p,q,m,n=pp
    r=p+q-m-n;s=p-q+m-n;g=p-q-m+n
    u=2*np.sqrt(p*n)*np.tanh(v[4]);t=2*np.sqrt(q*m)*np.tanh(v[5])
    return r,s,g,u+t,t-u
def rho(w):
    r,s,g,c,k=w
    return (np.eye(4)+r*np.kron(Z,I2)+s*np.kron(I2,Z)+g*np.kron(Z,Z)+c*np.kron(X,X)+k*np.kron(Y,Y))/4

def quantum(w):
    r,s,g,c,k=w
    a=np.hypot(r+s,c-k);b=np.hypot(r-s,c+k)
    return h(r)+h(s)-sum(entr((z.clip(0))/4) for z in [1+g+a,1+g-a,1-g+b,1-g-b])
def target(w,u):
    r,s,g,c,k=w
    return 2*J(r/np.sqrt(2),s*u,(g*u+c*np.sqrt(1.-u*u))/np.sqrt(2))
def cross(w,angles,full=False):
    r,s,g,c,k=w
    a,b=angles[:2]
    za=np.cos(a);zb=np.cos(b)
    if full:
        v,d=angles[2:]
        xa=np.sin(a)*np.cos(v);ya=np.sin(a)*np.sin(v)
        xb=np.sin(b)*np.cos(d);yb=np.sin(b)*np.sin(d)
    else:
        xa=np.sin(a);xb=np.sin(b);ya=yb=0.
    return (chi(r,s,g,zb,np.hypot(c*xb,k*yb))+chi(s,r,g,za,np.hypot(c*xa,k*ya))-
            J(r*za,s*zb,g*za*zb+c*xa*xb+k*ya*yb))

@lru_cache(None)
def angles(u,n):
    t=np.linspace(0,np.pi,n,endpoint=False)
    v=np.vstack([v.ravel() for v in np.meshgrid(t,t)])
    return np.c_[v,np.array([[-np.pi/4,np.pi/4,0.,np.pi/2],[np.arccos(u),-np.arccos(u),np.pi/2,0.]])]
def best(w,u,n=22,full=True):
    a=angles(u,n);f=cross(w,a)
    K=target(w,u)
    idx=np.argsort(f)[-4:]
    z,d=f[idx[-1]]-K,a[:,idx[-1]]
    for i in idx:
        v=a[:,i] if not full else np.r_[a[:,i],.001,.001]
        o=minimize(lambda t:-cross(w,t,full=full),v,method='BFGS',options=dict(gtol=1.e-8,maxiter=50))
        if -o.fun-K>z:z,d=-o.fun-K,o.x
    return z,d

def worker(job):
    seed,u,mode=job
    rng=np.random.default_rng(seed)
    B=[.05,.20,.35,.49][seed%4]
    M=[.002,.02,.08,.22][(seed//4)%4]
    a=rng.normal(size=6)
    if seed%3:
        r=min(.85,1.6*B)
        p=(1+np.array([1,1,-1,-1])*r)/4
        a=np.r_[np.log(p),rng.uniform(.05,.95,2)]
    def raw(t):
        w=params(t)
        z=target(w,u)
        if mode=='gap':
            base=quantum(w)
        else:
            net=cross(w,angles(u,12))
            base=net.max()
        return (base-z+3*max(0.,B-abs(w[0])/np.sqrt(2))**2+8*max(0.,M-z)**2)*50
    o=minimize(raw,a,method='L-BFGS-B',options=dict(maxiter=180,ftol=1.e-14,gtol=1.e-8))
    w=params(o.x)
    z,d=best(w,u,n=30,full=True)
    cm=cross(w,np.array([-np.pi/4,np.arccos(u)]))-target(w,u)
    return dict(seed=seed,u=float(u),bias=B,minMeasured=M,mode=mode,score=float(o.fun),params=list(w),
           gap=float(quantum(w)-target(w,u)),original=float(cm),optimized=float(z),angles=d.tolist(),q=float(target(w,u)/2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=4);p.add_argument('--starts',type=int,default=24)
    a=p.parse_args()
    with ProcessPoolExecutor(a.workers) as pool,open('results/plane-rotations.jsonl','w') as f:
        for u in [np.sqrt(1/3),np.sqrt(2/3),.5,.45]:
            for mode in ['cross','gap']:
                v=list(pool.map(worker,[(262352+i,u,mode) for i in range(a.starts)]))
                for d in v:print(json.dumps(d),file=f,flush=True)
                b=min(v,key=lambda x:x['optimized'])
                y=min(v,key=lambda x:x['gap'])
                print(u,mode,'cross',b['optimized'],b['seed'],b['params'],'gap',y['gap'],y['seed'],flush=True)
