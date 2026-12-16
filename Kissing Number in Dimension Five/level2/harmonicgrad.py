"""Evaluate a fixed-size spherical harmonic dual and its gradient numerically."""
from fixedgrad import prepare,index,vectors,dot,weight
import numpy as np, math

def field(X,r):
    prev=(np.ones_like(X),np.zeros_like(X))
    out=[prev]
    if r<1:return out
    a=X;u=prev[0]
    out.append((a,u))
    for k in range(1,r):
        s=(2*k+3)/(k+3)
        h=k/(k+3)
        b=s*X*a-h*prev[0]
        v=s*(X*u+a)-h*prev[1]
        prev=a,u
        a,u=b,v
        out.append((a,u))
    return out

def value(X,N,params):
    dt=max(spec[3] for spec,M in params)
    P=field(X,max(spec[0] for spec,M in params))
    t=X[:,0]
    T,U,V,H,W=[prepare(x,dt) for x in X.T[:5]]
    val=np.zeros(len(X));grad=np.zeros_like(X)
    c=1./(N-3)
    d=2./math.comb(N-2,2)
    for (k,mode,s,r,fs),M in params:
        n=r+1
        a=T[0][:,:n];at=T[1][:,:n]
        l=weight(t,mode)
        dl=[0,1,-2,-1-4*t][mode]
        j=P[k][0]
        y=P[k][1]
        A=d*(1+s*j[:,0])
        la=a@M[:n,:n]
        aa=dot(a,la)
        v=A*aa
        ga=2*A[:,None]*la
        gt=d*s*aa*y[:,0]
        if fs:
            I=np.asarray(fs,dtype=int).T
            z,zt,zu,zv=vectors(T,U,V,s,I)
            f,ft,fx,fy=vectors(T,H,W,s,I)
            z0=z@M[n:,:n];f0=f@M[n:,:n]
            z1=z@M[n:,n:];f1=f@M[n:,n:]
            az=dot(a,z0);af=dot(a,f0);zf=dot(z,f1)
            B=c*(j[:,1]+s*j[:,2])
            C=c*(j[:,3]+s*j[:,4])
            D=j[:,5]
            v+=c*(dot(z,z1)+dot(f,f1))+2*(az*B+af*C+zf*D)
            ga+=2*(B[:,None]*z0+C[:,None]*f0)
            a1=a@M[:n,n:]
            gz=2*(c*z1+B[:,None]*a1+D[:,None]*f1)
            gf=2*(c*f1+C[:,None]*a1+D[:,None]*z1)
            gt+=dot(zt,gz)+dot(ft,gf)
            grad[:,1]+=l*(dot(zu,gz)+2*c*az*y[:,1])
            grad[:,2]+=l*(dot(zv,gz)+2*c*s*az*y[:,2])
            grad[:,3]+=l*(dot(fx,gf)+2*c*af*y[:,3])
            grad[:,4]+=l*(dot(fy,gf)+2*c*s*af*y[:,4])
            grad[:,5]+=l*(2*y[:,5]*zf)
        gt+=dot(ga,at)
        val+=v*l
        grad[:,0]+=gt*l+v*dl
    return val,grad

def all_harmonics(X,N,params):
    Z=np.zeros(len(X));H=np.zeros_like(X)
    if len(params)==0:return Z,H
    cols=list(index())
    for j in range(0,len(X),360):
        sl=slice(j,j+360)
        v,g=value(np.vstack([X[sl][:,i] for i in cols]),N,params)
        Z[sl]=v.reshape(6,-1).sum(0)
        for q,u in zip(cols,np.split(g,6)):H[sl,q]+=u
    return Z,H

def test():
    from harmonic import blocks,dummy
    rng=np.random.default_rng(1974)
    X=rng.uniform(-.5,.5,(495,6))
    w=rng.uniform(.02,10,len(X))
    A,B,meta=blocks(dummy(X),w,43,9,0)
    t=rng.normal(size=A.shape[1])
    params=[(spec,L.T@b.mat(t)@L) for b,(spec,L) in zip(B,meta)]
    v,g=all_harmonics(X,43,params)
    err=np.max(np.abs(v-A@t))
    d=rng.normal(size=X.shape)
    eps=1e-6
    r=(all_harmonics(X+eps*d,43,params)[0]-all_harmonics(X-eps*d,43,params)[0])/(2*eps)
    err2=np.max(np.abs(dot(g,d)-r))
    print('checks against assembled dual and central differences',err,err2,flush=True)
    if err>1e-7 or err2>1e-5:raise RuntimeError
if __name__=='__main__':test()
