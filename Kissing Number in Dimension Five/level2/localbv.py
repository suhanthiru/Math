"""Numerical fixed-cardinality three-point solver for the near-contact cap.
The sampled dual becomes a certificate only after a continuum sign test.
"""
import math, sys, contextlib, io, time, argparse
import numpy as np
from numpy.polynomial.chebyshev import chebvander
from scipy.optimize import minimize
from condition import transform_matrix
from ipm import Cone,Rows,solve
from model import Block,BASE

def grid(s,d,interiors=True):
    # Sort x >= y >= z. At fixed x,y the determinant gives both z endpoints.
    # The unit circle parametrization implies z <= y iff
    # y>=-sqrt((1+x)/2) for some feasible z.
    X=-1+(1+s)*np.sin(np.linspace(0,np.pi*.5,d+1))**2
    X=X[X>=-.5]
    X=np.r_[X,-.5]
    temp=[]
    for x in X:
        Y=-math.sqrt((1+x)/2)
        for y in Y+(x-Y)*np.sin(np.linspace(0,np.pi*.5,d+1))**2:
            r=math.sqrt(max((1-x*x)*(1-y*y),0))
            l=x*y-r
            h=min(y,x*y+r)
            if h<l-1.e-10:continue
            Z=l+(h-l)*np.sin(np.linspace(0,np.pi*.5,d+1 if interiors else 2))**2
            temp.append(np.array([np.full(len(Z),x),np.full(len(Z),y),Z]).T)
    return unique(np.vstack(temp))
def unique(X):
    H=np.sort(X,axis=1)[:,::-1].copy()
    idx=np.unique(np.round(H,10),axis=0,return_index=True)[1]
    return H[idx]

def zonal(dim,k,X,A):
    p=np.ones_like(X)
    yield p
    if k==0:return
    q=X
    yield q
    for i in range(1,k):
        p,q=q,((2*i+dim-2)*X*q-i*A*p)/(i+dim-2)
        yield q

class Three:
    def __init__(self,d=12,top=20,S=1/3,N=15,m=4):
        self.d=d;self.top=top;self.S=S;self.N=N;self.dim=m
        blocks=[];n=0
        for k in range(d+1):
            b=Block((k,),list(range(d-k+1)),n)
            blocks.append(b);n=b.end
        self.blocks=blocks
        self.cone=Cone(blocks,n+top+1)
        self.n=n+top
        T=np.cos((np.arange(128)+.5)*np.pi/128)
        X=.5*((S+1)*T+S-1)
        B=chebvander(T,d)
        self.metric=[]
        for b in self.blocks:
            A=B[:,:b.dim]*(1-X[:,None]**2)**(b.lam[0]/2)
            H=(A.T@A)/128.
            L=np.linalg.inv(np.linalg.cholesky(H+1.e-14*np.eye(b.dim)))
            self.metric.append((b,L,transform_matrix(b,L)))
    def rows(self,U):
        # Average over the three positions of the root. Cyclic permutations
        # already suffice when the block matrices are symmetric.
        x=U;y=np.roll(x,-1,axis=1);z=np.roll(x,1,axis=1)
        B=chebvander((2*x+1-self.S)/(1+self.S),self.d)
        C=np.roll(B,-1,axis=1)
        R=np.zeros((len(U),self.n))
        A=1-x*x
        for b,H in zip(self.blocks,zonal(self.dim-1,self.d,z-x*y,A*(1-y*y))):
            k=b.lam[0]
            E=B[:,:,:b.dim]
            F=C[:,:,:b.dim]
            D=E*A[:,:,None]**k+(self.N-2)*F*H[:,:,None]
            Z=np.einsum('bji,bjk->bik',E,D)
            R[:,b.sl]=b.vec((Z+Z.transpose(0,2,1))/6)
        for k,H in enumerate(zonal(self.dim,self.top,x,1.)):
            if k:R[:,self.cone.k+k-1]=1+(self.N-1)*H.mean(1)
        return R
    def points(self,x,y):
        # Parameterize all sorted feasible triples smoothly by [0,1]^3.
        # Active bounds simplify: for x>=y and -.5<=x<=S<.5, zmax=y.
        # This follows from det(x,y,y)=(1-x)(1+x-2y^2) >=0.
        u=(self.S+.5)*x-.5
        a=-np.sqrt((1+u)*.5)
        v=a+(u-a)*y
        l=u*v-np.sqrt(np.maximum((1-u*u)*(1-v*v),0))
        return u,v,l
    def boost(self,coord):
        x,y,z=coord.T
        u,v,l=self.points(x,y)
        return np.column_stack([u,v,l+(v-l)*z])
    def params(self,U):
        u,v,t=U.T
        x=(u+.5)/(self.S+.5)
        a=-np.sqrt((1+u)*.5)
        y=(v-a)/np.maximum(u-a,1.e-12)
        l=u*v-np.sqrt(np.maximum((1-u*u)*(1-v*v),0))
        z=(t-l)/np.maximum(v-l,1.e-12)
        return np.clip(np.column_stack([x,y,z]),0.,1.)
    def score(self,U,theta):
        x=U;y=np.roll(x,-1,axis=1);z=np.roll(x,1,axis=1)
        B=chebvander((2*x+1-self.S)/(1+self.S),self.d)
        C=np.roll(B,-1,axis=1)
        R=np.zeros_like(U)
        A=1-x*x
        for b,H in zip(self.blocks,zonal(self.dim-1,self.d,z-x*y,A*(1-y*y))):
            k=b.lam[0]
            E=B[:,:,:b.dim]
            F=C[:,:,:b.dim]
            R+=np.sum((E@b.mat(theta))*(E*A[:,:,None]**k+(self.N-2)*F*H[:,:,None]),axis=2)
        for k,H in enumerate(zonal(self.dim,self.top,x,1.)):
            if k:R+=theta[self.cone.k+k-1]*(1+(self.N-1)*H)
        return R.mean(1)
    def separate(self,theta,pool,count):
        v=self.score(pool,theta)
        ii=v.argsort()[::-1]
        X=self.params(pool[ii[:3*count]])
        # Box-constrained simultaneous local search with independent
        # gradients. Each dimension uses its own finite difference.
        def fun(a):
            P=a.reshape((-1,3))
            # NumPy chebvander and all arithmetic extend to complex inputs.
            D=np.concatenate([P,*[P+1j*1.e-15*e for e in np.eye(3)]])
            R=self.score(self.boost(D),theta).reshape(4,-1)
            return -R[0].real.sum(),-R[1:].imag.T.ravel()*1.e15
        X=X[::3]
        opt=minimize(fun,X.ravel(),method='L-BFGS-B',jac=True,bounds=[(0.,1.)]*X.size,
                     options={'maxiter':32,'ftol':1.e-14,'maxcor':5,'maxls':15})
        Y=self.boost(opt.x.reshape((-1,3)))
        top=self.score(Y,theta)
        return np.vstack([pool[ii[:count]],Y]),v[ii[0]],top.max()
    def search(self,name,mesh=16,loops=10,count=160,verbose=False):
        U=grid(self.S,mesh)
        V=grid(self.S,mesh*2)
        rng=np.random.default_rng(1632)
        t0=time.monotonic()
        for r in range(loops):
            A=np.empty((len(U)+1,self.n+1))
            A[1:,:-1]=self.rows(U)
            for b,L,T in self.metric:A[1:,b.sl]=A[1:,b.sl]@T.T
            A[1:,-1]=-1.
            off=.1;bias=.15
            e=self.cone.ones*off;e[-1]=1.
            A[0]=-self.cone.ones;A[0,-1]=0.
            x=np.full(len(A),.99/len(U))
            x[0]=off
            c=np.full(len(A),bias);c[0]=1
            best=[]
            def cb(k,z,v):
                best[:]=[z]
                if k>=14:
                    t=v+(z.x[0]-off)*self.cone.ones;t[-1]=1.
                    if self.cone.min(t)>1.e-7:return True
                return False
            with contextlib.redirect_stdout(sys.stdout if verbose else io.StringIO()):
                try:
                    q=solve(Rows(A),self.cone,e,c,x,mu0=1.e-5,pshift=.01,reg=5.e-14,refine=1,
                            steps=55,frac=.93,tol=3.e-8,callback=cb)
                except (np.linalg.LinAlgError,ArithmeticError):
                    q=best[-1]
            del A
            y=q.y[:-1].copy();mass=q.x[1:].sum()
            for b,L,T in self.metric:y[b.sl]=b.vec(L.T@b.mat(q.y)@L)
            active=np.argsort(-q.x[1:])[:2*count]
            pool=np.vstack([V,self.boost(rng.random((count*12,3))),U[active]])
            W,coarse,peak=self.separate(y,pool,count)
            sampled=self.score(U,y)
            print('round',r,'size',len(U),'mass',round(mass,4),'primal %.6g dual %.6g sample %.6g coarse %.6g peak %.6g'%(q.x[0]-off,e@q.y-bias-off,max(sampled),coarse,peak),
                  'time',round(time.monotonic()-t0,1),flush=True)
            np.savez(BASE/'scratch'/(name+'.npz'),X=U,p=q.x[1:],theta=y,d=self.d,top=self.top,S=self.S,N=self.N,m=self.dim)
            if max(peak,coarse)<-1.e-7 or q.x[0]-off>1.e-7:break
            U=unique(np.vstack([U,W]))
        return q
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k,d in dict(s=1/3,d=12,top=20,N=15,m=4,mesh=15,loops=10,count=120,name='ct',verbose=False).items():
        if type(d)==bool:p.add_argument('--'+k,action='store_true')
        else:p.add_argument('--'+k,type=type(d),default=d)
    a=p.parse_args()
    print(a,flush=True)
    q=Three(a.d,a.top,a.s,a.N,a.m)
    Y=grid(a.s,4)
    t=np.random.default_rng(234).normal(size=q.n)
    assert max(abs(q.rows(Y)@t-q.score(Y,t)))<1.e-10
    assert max(abs(q.boost(q.params(Y))-Y).ravel())<1.e-9
    q.search(a.name,a.mesh,a.loops,a.count,a.verbose)
