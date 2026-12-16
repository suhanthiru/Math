"""All moment directions for the gap Hessian. The test includes variations
of both marginals, as required for a local minimum in the full state space.
The objective is diagnostic. A positive test does not imply stationarity.
"""
from cqc import *
from gibbs import design,gibbs
from check_oblique_states import logmean_inverse
from controls import crossed
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import argparse,json

@lru_cache(None)
def prep(n):
    P=design(n)
    k=n*n+2
    T=P/np.linalg.norm(P,axis=(1,2))[:,None,None]**2
    # Dual moment reconstruction. All omitted directions are invisible
    # to both measured tables and to the two partial traces.
    A=T.reshape(len(T),2,n,2,n).trace(axis1=2,axis2=4)
    B=T.reshape(len(T),2,n,2,n).trace(axis1=1,axis2=3)
    F=np.stack([z.diagonal(axis1=1,axis2=2).real.reshape(len(T),2,n)
        for z in [T,basis(2,n).conj().T@T@basis(2,n)]])
    return T,A,B,F

def slope(r,T,inv=False):
    l,U=np.linalg.eigh(r)
    l=l.clip(1.e-17)
    w=U.conj().T@T@U
    j=logmean_inverse(l,l[:,None])
    if inv:
        j=1/j
        w-=np.einsum('aij,ji->a',T,r)[:,None,None]*np.eye(len(l))
    return ((w*j).reshape(len(T),-1)@w.reshape(len(T),-1).conj().T).real

def redhess(r,full=False,scaled=True):
    n=len(r)//2
    T,A,B,F=prep(n)
    a,b=reduce(r)
    P=design(n)
    K=slope(r,P,True)
    M=slope(a,A)+slope(b,B)
    def add(p,x):
        x=x.reshape(len(T),-1)
        return (x/p.ravel().clip(1.e-17))@x.T
    for f,p in zip(F,tables(r)):
        M+=add(p,f)-add(p.sum(0),f.sum(1))-add(p.sum(1),f.sum(2))
    if scaled:
        e,V=np.linalg.eigh(K)
        W=V*np.sqrt(e.clip(0.))
        R=np.eye(len(T))-W.T@M@W
    else:
        R=np.linalg.inv(K)-M
    if full:
        return R,K,M
    return np.linalg.eigvalsh(R)

def check():
    rng=np.random.default_rng(32704)
    for n in (2,3,4):
        v=rng.normal(size=len(design(n)))*.12
        r,H,_=gibbs(v,n)
        P=design(n)
        q=rng.normal(size=len(P));q/=np.linalg.norm(q)
        R,K,M=redhess(r,True,False)
        l,U=np.linalg.eigh(r)
        O=np.einsum('i,ijk->jk',np.linalg.solve(K,q),P)
        J=U.conj().T@O@U-np.vdot(r,O)*np.eye(2*n)
        T=U@(J/logmean_inverse(l,l[:,None]))@U.conj().T
        angles=H.ravel()
        if np.max(abs(np.einsum('aij,ji->a',P,T)-q))>1.e-9: raise ValueError('moments')
        h=1.e-4
        g=(info(r+h*T)['gap']+info(r-h*T)['gap']-2*info(r)['gap'])/h**2
        if abs(g-q@R@q)>3.e-6:raise ValueError('derivatives',g,q@R@q)
    print('finite differences passed',flush=True)

def record(r):
    a,b=reduce(r)
    e=redhess(r)
    return dict(**crossed(r),bottom=e[0],negative=int(sum(e<-1.e-10)),
                x=np.vdot(a,X).real,z=np.vdot(a,Z).real)
def sample(n=3,count=3200,seed=38811):
    rng=np.random.default_rng(seed)
    out=[]
    for k in range(count):
        v=rng.normal(size=len(design(n)))
        v[:3]*=[1.,.1,1.]
        v*=rng.uniform(.02,1.5)
        if k%3==1:
            b=proj(ket(n))+proj(unit([0.]+[1.]*(n-1)))
            v+=1.1*np.einsum('ijk,kj->i',design(n),np.kron(I2,b)).real
        if k%3==2:v[n*n+2:]*=.04
        r,_,_=gibbs(v,n)
        d=record(r)
        out.append(dict(**d,n=n,k=k,v=v.tolist()))
    return out

def show(data):
    for group in [data,[r for r in data if r['crossed1']<0 and r['crossed2']<0],
            [r for r in data if r['gap']<.01*r['quant']]]:
        if group:
            best=max(group,key=lambda u:u['bottom'])
            print(len(group),sum(r['negative']==0 for r in group),'max',
                 {k:best[k] for k in ('k','bottom','gap','quant','crossed1','crossed2')},flush=True)
        else:print('empty',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--count',type=int,default=1800)
    parser.add_argument('--out',default='results/joint-hessian.jsonl')
    args=parser.parse_args()
    check()
    with open(args.out,'w') as f:
        for n in [3,2,4]:
            data=sample(n,args.count)
            for r in data:print(json.dumps(r),file=f)
            print('n',n,flush=True);show(data)
