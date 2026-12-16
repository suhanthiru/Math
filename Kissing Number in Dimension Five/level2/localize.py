"""Rooted positive kernels extending the degree-nine constraint.
Every new column is a linear functional of sets of size at most four.
"""
import itertools as it, sys, time, math
from dataclasses import dataclass
from support import *
from numpy.polynomial.chebyshev import chebvander as cheb
import scipy.linalg as la

def legs(xs,s):
    # An unordered distinguished pair and the remaining sites in original order.
    ed=list(combinations(range(s),2))
    for i,j in ed:
        r=[k for k in range(s) if k not in (i,j)]
        A=xs[s-1]
        def edge(a,b):return A[:,ed.index((min(a,b),max(a,b)))]
        t=edge(i,j)
        U=[(edge(i,k),edge(j,k)) for k in r]
        yield t,U,edge(*r) if s==4 else None

def proj(t,a,b,ip=1.):
    u,v=a;x,y=b
    return (1.-t*t)*ip-u*x-v*y+t*(u*y+v*x)
def zonal(t,U,r,k):
    if not k:return np.ones(len(t))
    x=proj(t,U[0],U[0])
    if len(U)==1:return x**k
    y=proj(t,U[1],U[1])
    z=proj(t,U[0],U[1],r)
    a,b=1.,z
    for j in range(2,k+1):a,b=b,((2*j-1)*z*b-(j-1)*x*y*a)/j
    return b
def weight(t,kind):
    return (1+t if kind&1 else 1.)*(1-2*t if kind&2 else 1.)
def terms(k,parity,d):
    # (i,-1,-1) indicates a separate edge offset. Other terms
    # add one copy for every site outside the edge.
    out=[(i,-1,-1) for i in range(d+1)] if not k and parity==1 else []
    for n in range(d+1):
        for i in range(n+1):
            for a in range(n-i+1):
                b=n-i-a
                if a>b or (a==b and parity==1):out.append((i,a,b))
    return sorted(out,key=lambda v:(sum(max(x,0) for x in v),v))
def factors(t,U,parity,d,fs):
    f=cheb((4*t+1)/3,d).T
    B=np.zeros((len(fs),len(t)))
    if U is not None:
        a,b=(cheb((4*x+1)/3,d).T for x in U)
    for p,(i,j,k) in enumerate(fs):
        if j<0:
            if U is None:B[p]=f[i]
        elif U is not None:
            B[p]=f[i]*a[j]*b[k]
            if j!=k:B[p]+=parity*f[i]*a[k]*b[j]
    return B.T
@dataclass
class Local:
    k:int
    parity:int
    d:int
    kind:int
    def __post_init__(self):self.fs=terms(self.k,self.parity,self.d)
    def degree(self):
        return 3*self.k+2*self.d+self.kind.bit_count()
    def pieces(self,xs):
        z=offsets(xs)
        for s in range(2,5):
            if s==2 and (self.k or self.parity<0):continue
            sl=slice(z[s-1],z[s])
            for t,U,r in legs(xs,s):
                h=weight(t,self.kind)*np.ones(len(t))
                if s==2:
                    L=factors(t,None,1,self.d,self.fs)
                    yield sl,h,L,L,1
                else:
                    L=factors(t,U[0],self.parity,self.d,self.fs)
                    Z=zonal(t,U,r,self.k)
                    if s==3:
                        yield sl,h*Z,L,L,1
                        if not self.k and self.parity==1:
                            H=factors(t,None,1,self.d,self.fs)
                            yield sl,h,L,H,2
                    else:
                        R=factors(t,U[1],self.parity,self.d,self.fs)
                        yield sl,h*Z,L,R,2
    def matrix(self,xs,w):
        v=np.zeros((len(self.fs),len(self.fs)))
        diag=np.zeros_like(v)
        for sl,h,A,B,p in self.pieces(xs):
            t=w[sl]*h
            if p==1:diag+=A.T@(t[:,None]*A)
            else:v+=A.T@(t[:,None]*B)
        diag=.5*(diag+diag.T)
        return v+v.T+diag,diag
    def column(self,xs,vec):
        if vec.ndim==1:vec=vec[:,None]
        out=np.zeros((sum(map(len,xs)),vec.shape[1]))
        for sl,h,A,B,p in self.pieces(xs):out[sl]+=p*h[:,None]*(A@vec)*(B@vec)
        return out
    def negative(self,xs,w,tol=1e-9):
        M,D=self.matrix(xs,w)
        d,V=np.linalg.eigh(D)
        keep=d>tol*max(d[-1],1.e-30)
        T=V[:,keep]/np.sqrt(d[keep])
        val,R=np.linalg.eigh(T.T@M@T)
        return val,T@R

def report(xs,w,maxdegree,ellmax=4):
    t=time.monotonic()
    for k in range(ellmax+1):
        for parity in (1,-1):
            for kind in (0,1,2,3):
                d=(maxdegree-3*k-kind.bit_count())//2
                if d<int(parity<0):continue
                obj=Local(k,parity,d,kind)
                val,V=obj.negative(xs,w)
                print(k,parity,kind,'d',d,'n',len(obj.fs),'negative',sum(val<-1e-6),'min',round(val[0],8),'time',round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    name=sys.argv[1]
    xs,w=load(BASE/'scratch'/(name+'.npz'))
    report(xs,w,int(sys.argv[2]))
