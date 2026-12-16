"""Structured Gibbs states with small, possibly negative, crossed bounds.
For n=3 the singled-out rays have squared overlap 1/3, for n=4
the two balanced sign matrices commute. Includes marginal variations.
"""
from joint_hessian import *
from itertools import product

def structured(n,az,ax,d,f,lam,tilt=0.,sign=1.):
    if n==3:
        q=ket(n);r=fourier(n)[:,0]
        w=unit([0,1,-1])
        D=2*proj(q)-np.eye(3)
        F=2*proj(r)-np.eye(3)
        B=-lam*proj(w)+tilt*(D+F)
    elif n==4:
        D=np.diag([1.,-1.,1.,-1.])
        F=fourier(n)@D@fourier(n).conj().T
        B=-lam*(D@F+np.eye(4))/2+tilt*(D+F)
    else:raise ValueError('dimension')
    H=np.kron(az*Z+ax*X,np.eye(n))+np.kron(I2,B)+np.kron(d*Z,D)+sign*np.kron(f*X,F)
    P=design(n)
    return np.einsum('ijk,kj->i',P,H).real/np.linalg.norm(P,axis=(1,2))**2

def measure(r,v):
    n=len(r)//2
    d=record(r)
    P=design(n)
    R,K,M=redhess(r,True)
    V=np.linalg.inv(K)-M
    a,b=reduce(r)
    r1=dict(lowA=np.linalg.eigvalsh(V[:3,:3])[0],
           lowB=np.linalg.eigvalsh(V[3:2+n*n,3:2+n*n])[0],
           lowI=np.linalg.eigvalsh(V[2+n*n:,2+n*n:])[0],
           marg=np.linalg.eigvalsh(V[:2+n*n,:2+n*n])[0])
    return dict(**d,**r1)
def structured_samples(n,seed=38294):
    rng=np.random.default_rng(seed)
    rec=[]
    for a,d,t,b,s in product([.08,.24,.48,.8],[.025,.08,.22,.36,.6,.8],[0.,1.2,3.5,6.,9.],
                                 [0.,-.12,.3],[0.,1.]):
        arg=[a,a,d,d,t,b,1.]
        x=structured(n,*arg)
        if s==1.:
            x+=rng.normal(size=len(x))*d*rng.uniform(.002,.16)
        r,H,g=gibbs(x,n)
        rec.append(dict(k=len(rec),n=n,v=x.tolist(),par=arg,s=s,**measure(r,x)))
    return rec
def stats(rec):
    for a in [rec,[r for r in rec if max(r['crossed1'],r['crossed2'])<0],
              [r for r in rec if r['gap']<0]]:
        if not a:continue
        print('n',a[0]['n'],'total',len(a),'min G',min(r['gap'] for r in a))
        for label in ('bottom','lowA','lowB','lowI','marg'):
            m=max(a,key=lambda r:r[label])
            print(label,'positive',sum(r[label]>=0 for r in a),'max',float(m[label]),m['k'])
if __name__=='__main__':
    with open('results/joint-structured.jsonl','w') as f:
        for n in [3,4]:
            r=structured_samples(n)
            stats(r)
            for x in r:print(json.dumps(x),file=f)
