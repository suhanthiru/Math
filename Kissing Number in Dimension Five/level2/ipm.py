"""Infeasible-start Nesterov-Todd predictor-corrector for a sampled moment problem.

Max c'x where x >= 0,  e + A'x = P psd.
Min e'Y where Y psd,  -c - A Y = s >= 0.
Svec uses sqrt(2) on off-diagonal entries. Trailing entries are scalar PSD cones.
A dual feasible here need not satisfy the constraints away from the sample.
"""
import time, sys
import numpy as np
import scipy.linalg as la
from condition import transform_matrix
from dataclasses import dataclass

class Cone:
    def __init__(self,blocks,n):
        self.blocks=blocks
        self.k=blocks[-1].end
        self.n=n
        self.tail=slice(self.k,n)
        assert self.k<=n
        self.ones=np.ones(n)
        for b in blocks:
            self.ones[b.sl]=b.vec(np.eye(b.dim))
        self.dim=int(self.ones.sum())
    def min(self,z):
        return min(z[self.tail].min(initial=np.inf),*(np.linalg.eigvalsh(b.mat(z))[0] for b in self.blocks))
    def init(self,z,reg,mu):
        a=np.maximum(z,reg)
        y=mu/a
        for b in self.blocks:
            w,q=np.linalg.eigh(b.mat(z))
            r=np.maximum(w,reg)
            a[b.sl]=b.vec((q*r)@q.T)
            y[b.sl]=b.vec((q*(mu/r))@q.T)
        return a,y

class Scaling:
    def __init__(self,cone,p,y):
        self.cone=cone
        self.p=p;self.y=y
        self.frames=[]
        for b in cone.blocks:
            L=np.linalg.cholesky(b.mat(p))
            M=np.linalg.cholesky(b.mat(y))
            U,v,Vt=np.linalg.svd(M.T@L)
            B=(L@Vt.T)/np.sqrt(v)
            C=(M@U)/np.sqrt(v)
            self.frames.append((b,B,C,v,B@B.T))
        sl=cone.tail
        self.tv=p[sl]/y[sl]
    def add(self,H):
        # only lower triangle is used
        for b,B,C,v,W in self.frames:H[b.sl,b.sl]+=transform_matrix(b,W)
        i=np.arange(self.cone.k,self.cone.n)
        H[i,i]+=self.tv
    def apply(self,z):
        u=np.empty_like(z)
        for b,B,C,v,W in self.frames:u[b.sl]=b.vec(W@b.mat(z)@W)
        sl=self.cone.tail
        u[sl]=self.tv*z[sl]
        return u
    def center(self,target,dp,dy):
        z=-self.p.copy()
        for b,B,C,v,W in self.frames:
            d1=C.T@b.mat(dp)@C
            d2=B.T@b.mat(dy)@B
            J=d1@d2
            R=-(J+J.T)/(v[:,None]+v[None,:])
            R.flat[::b.dim+1]+=target/v
            z[b.sl]+=b.vec(B@R@B.T)
        sl=self.cone.tail
        z[sl]+=(target-dp[sl]*dy[sl])/self.y[sl]
        return z
    def step(self,dp,dy,dx,ds,x,s):
        sl=self.cone.tail
        ma=min(-1.,(dx/x).min(), (dp[sl]/self.p[sl]).min(initial=0.))
        mb=min(-1.,(ds/s).min(), (dy[sl]/self.y[sl]).min(initial=0.))
        for b,B,C,v,W in self.frames:
            f=1./np.sqrt(v)
            U=C*f
            V=B*f
            ma=min(ma,np.linalg.eigvalsh(U.T@b.mat(dp)@U)[0])
            mb=min(mb,np.linalg.eigvalsh(V.T@b.mat(dy)@V)[0])
        return -1./ma,-1./mb

class Rows:
    def __init__(self,A):
        self.A=A
        self.m,self.n=A.shape
    def right(self,r): return self.A@r
    def left(self,l): return l@self.A
    def hess(self,D):
        H=np.zeros((self.n,self.n),order='F')
        size=max(128,3_000_000//self.n)
        for i in range(0,self.m,size):
            sl=slice(i,i+size)
            G=self.A[sl]*np.sqrt(D[sl])[:,None]
            la.blas.dsyrk(1.,G.T,beta=1.,c=H,overwrite_c=1,lower=1)
        return H

@dataclass
class Point:
    x:np.ndarray
    p:np.ndarray
    s:np.ndarray
    y:np.ndarray
    def gap(self):return self.x@self.s+self.p@self.y

class Equations:
    def __init__(self,A,sc,D,reg=0.,refine=0):
        self.A=A; self.sc=sc; self.D=D; self.refine=refine
        H=A.hess(D)
        sc.add(H)
        i=np.diag_indices(A.n)
        self.asc=1/np.sqrt(H[i])
        H*=self.asc[None,:]
        H*=self.asc[:,None]
        H[i]+=reg
        self.factor(H)
    def factor(self,H):
        self.L,info=la.lapack.dpotrf(H,lower=1,overwrite_a=1,clean=0)
        if info:raise ArithmeticError(f"Cholesky failure at index {info}")
        self.dr=float(np.diag(self.L).min())
    def trisol(self,r):
        t,info=la.lapack.dpotrs(self.L,r*self.asc,lower=1,overwrite_b=1)
        if info:raise ArithmeticError('solve failure')
        return self.asc*t
    def direction(self,rp,rd,S,T):
        # S=dP+W dY W. T=dx - D A dy  (rd correction already included).
        rhs=S-rp-self.A.left(T)
        dy=self.trisol(rhs)
        old=np.inf
        for k in range(self.refine+1):
            a=self.A.right(dy)
            dx=T+self.D*a
            ds=rd-a
            dp=S-self.sc.apply(dy)
            h=dp-rp-self.A.left(dx)
            err=np.linalg.norm(h)
            if err>old:
                dy,dp,dx,ds,err=prev
                break
            if k==self.refine or err<getattr(self,'refine_floor',2.e-13):break
            old=err
            prev=(dy,dp,dx,ds,err)
            dy=dy+self.trisol(h)
        return Point(dx,dp,ds,dy),err

def solve(A,cone,e,c,x0,mu0=1.e-3,pshift=0.01,reg=0.,refine=1,steps=80,frac=.98,
          tol=1.e-8,callback=None,initial=None,start=0,corrector=1.,method=Equations,adaptive=False):
    t0=time.monotonic()
    if initial is None:
        x=x0.copy()
        p,y=cone.init(e+A.left(x),pshift,mu0)
        s=mu0/x
    else:x,p,s,y=initial.x,initial.p,initial.s,initial.y
    print("   k    secs        primal           dual     gap         rp        rd      stepP    stepD      sigma     minchol     direrr       eigP       eta")
    row=''
    for k in range(start,steps+1):
        z=Point(x,p,s,y)
        v=e+A.left(x)
        rp=v-p;rd=-c-A.right(y)-s
        gap=z.gap()
        mu=gap/(A.m+cone.dim)
        pn=np.linalg.norm(rp); dn=np.linalg.norm(rd)
        if not row:row=' '*49
        print("%4d %7.1f %15.10f %15.10f %9.2e %9.2e %9.2e %s %10.2e %10.2e"%(
              k,time.monotonic()-t0,c@x,e@y,gap,pn,dn,row,cone.min(v),y[cone.k] if cone.n>cone.k else 0.),flush=True)
        if callback and callback(k,z,v):break
        if max(gap,pn,dn)<tol or k==steps:break
        D=x/s
        sc=Scaling(cone,p,y)
        if adaptive and hasattr(A,'digits'):
            cap=getattr(A,'max_digits',A.digits)
            A.max_digits=cap
            last=getattr(A,'last_dr',.01)
            A.digits=min(cap,5 if last>.002 and gap>1.e-3 else (6 if last>.00025 else 7))
            try:
                eq=method(A,sc,D,reg,refine)
            except ArithmeticError:
                if A.digits==cap:raise
                A.digits=cap
                eq=method(A,sc,D,reg,refine)
            A.last_dr=eq.dr
        else:eq=method(A,sc,D,reg,refine)
        if adaptive:eq.refine_floor=max(2.e-13,min(3.e-7,pn*.0003))
        Ta=-x-D*rd
        da,err=eq.direction(rp,rd,-p,Ta)
        ap,ad=sc.step(da.p,da.y,da.x,da.s,x,s)
        trial=Point(x+ap*da.x,p+ap*da.p,s+ad*da.s,y+ad*da.y)
        sigma=np.clip(trial.gap()/gap,0.,1.)**3
        target=sigma*mu
        S=sc.center(target,da.p,corrector*da.y)
        T=Ta+(target-corrector*da.x*da.s)/s
        d,err=eq.direction(rp,rd,S,T)
        ap,ad=sc.step(d.p,d.y,d.x,d.s,x,s)
        ap*=frac;ad*=frac
        row="%8.5f %8.5f %10.2e %11.2e %10.2e"%(ap,ad,sigma,eq.dr,err)
        del eq
        x=x+ap*d.x;p=p+ap*d.p
        s=s+ad*d.s;y=y+ad*d.y
        if not np.isfinite(s).all() or not np.isfinite(x).all():raise ArithmeticError('nonfinite weight')
    return z
