"""Check the Schur remainder on third-symbol sectors for a qubit-supported anchor."""
from itertools import product
import numpy as np
from scipy import linalg as la
from math import sqrt
from time import perf_counter

def words(q,n):
    return np.array(list(product(range(q),repeat=n)))

def data(p,n):
    q=p.dtype
    H=3**n
    a=words(3,n);b=words(2,n)
    Q=b@(3**np.arange(n)[::-1])
    # V=u tensor I. MV, with M partial transposed on second.
    v=np.zeros((H,H,H),dtype=p.dtype)
    v[Q]=p[:,None,None]*np.eye(H)
    h=v.reshape([3]*(2*n)+[H])
    for k in range(n):
        t=np.moveaxis(h,[k,n+k],[0,1])
        d=.5*(t[0,0]+t[1,1]+t[2,2])
        for i in range(3):t[i,i]-=d
    D=np.einsum('i,ijk->jk',p.conj(),v[Q])
    B=v.reshape(H*H,H)@la.inv(la.cholesky(D,lower=False))
    return a,Q,B.reshape(H,H,H)

def blocks(n,which):
    coeff=3**np.arange(n)[::-1]
    x=np.zeros(1,int);y=x.copy()
    p=np.eye(1)
    for k,j in enumerate(which):
        g=np.array([(a,b) for a,b in product(range(3),repeat=2) if (a==2)+(b==2)==j])
        x=(x[:,None]+coeff[k]*g[:,0]).ravel()
        y=(y[:,None]+coeff[k]*g[:,1]).ravel()
        p=np.kron(p,np.eye(len(g))-.5*(g[:,None,:]==g[None,:,::-1]).all(axis=2))
    return x,y,p

def get_r(x,y,B):
    h=len(x)
    z=np.empty((h,h),dtype=B.dtype)
    for i in range(h):
        z[i]=np.einsum('ij,ij->i',B[x[i],y],B[x,y[i]].conj())
    return z

def mats(p,n,case="all"):
    a,Q,B=data(p,n)
    for w in product(range(3),repeat=n):
        if case=='sorted' and w!=tuple(sorted(w)):continue
        if case=='no2' and 2 in w:continue
        x,y,A=blocks(n,w)
        R=get_r(x,y,B)
        yield w,x,y,A,R

def gen(n,s,seed=1):
    rng=np.random.default_rng(seed)
    a=words(2,n)
    if s=='real':p=rng.normal(size=2**n)
    elif s=='complex':p=rng.normal(size=2**n)+1j*rng.normal(size=2**n)
    elif s=='ghz':p=((a.sum(1)==n)|(a.sum(1)==0)).astype(float)
    elif s=='prod':p=(a.sum(1)==0).astype(float)
    elif s[0]=='w':
        p=(a.sum(1)==int(s[1:])).astype(float)
    elif s=='near':
        p=(a.sum(1)==0).astype(float)+.002*rng.normal(size=2**n)
    elif s=='dip':p=(a.sum(1)==1).astype(float)+.2*rng.normal(size=2**n)
    return p/la.norm(p)

def trial(n=3,s='w1',seed=1,detail=False):
    p=gen(n,s,seed)
    sorted=s[0]=='w' or s in ('ghz','prod')
    t=perf_counter()
    lo=0;hi=-1;worst=None
    for w,x,y,A,R in mats(p,n,'sorted' if sorted else 'all'):
        l=la.eigvalsh(R,A)
        if not any(w):hh=(l[0],l[-1])
        else:
            lo=min(lo,l[0])
            if l[-1]>hi:
                hi=l[-1];worst=w
        if detail:print(''.join(map(str,w)),'%.8f %.8f'%(l[0],l[-1]))
    print(n,s,seed,'000 (%.7f,%.7f)'%hh,'other (%.9f,%.9f)'%(lo,hi),worst,'seconds %.3f'%(perf_counter()-t),flush=True)
if __name__=='__main__':
    for n in [2,3,4]:
        for s in ['prod','near','w1','w2','ghz','real','complex','dip']:
            trial(n,s,detail=s=='w1')
