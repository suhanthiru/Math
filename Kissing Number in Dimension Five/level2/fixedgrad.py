"""Fixed-size rooted scalar dual values and first derivatives, float64 only."""
import numpy as np
import math
from itertools import combinations
from localize import weight
from numpy.polynomial.chebyshev import chebvander,chebder
from integercuts import edge

def legendre(k,a,b,c):
    # Z, Z_c, Z_(ab)
    p=a*b
    s=np.zeros_like(c)
    lo=(s+1,s,s)
    if k==0:return lo
    top=(c,s+1,s)
    for i in range(2,k+1):
        u=2-1/i;v=1-1/i
        d=[u*c*x-v*p*y for x,y in zip(top,lo)]
        d[1]+=u*top[0]
        d[2]-=v*lo[0]
        lo,top=top,d
    return top
def prepare(z,d):
    T=chebvander((4*z+1)/3,d)
    J=chebder(np.eye(d+1),axis=0,scl=4/3)
    return T,T[:,:len(J)]@J
def vectors(X,Y,Z,sign,I):
    i,j,k=I
    s=sign*(k!=j)
    A,B=X[0][:,i],X[1][:,i]
    U,V=Y[0][:,j],Y[0][:,k]
    P,Q=Z[0][:,j],Z[0][:,k]
    M=U*Q+s*V*P
    return A*M,B*M,A*(Y[1][:,j]*Q+s*Y[1][:,k]*P),A*(U*Z[1][:,k]+s*V*Z[1][:,j])
def dot(a,b):return np.einsum('ij,ij->i',a,b)
def piece(X,N,coeffs):
    t,u,v,x,y,w=X.T
    a=1-t*t-u*u-v*v+2*t*u*v
    b=1-t*t-x*x-y*y+2*t*x*y
    c=(1-t*t)*w-u*x-v*y+t*(u*y+v*x)
    vals=np.zeros(len(t))
    grads=np.zeros_like(X)
    d=max(r for (k,kind,r,p,fs),M in coeffs)
    f,U,V,X1,Y1=[prepare(z,d) for z in (t,u,v,x,y)]
    va=np.zeros(len(t));vb=va.copy();vc=va.copy()
    for (k,kind,r,p,fs),M in coeffs:
        g=weight(t,kind)
        dg=[0,1,-2,-1-4*t][kind]
        J=np.asarray(fs,dtype=int).T
        z,zt,zu,zv=vectors(f,U,V,p,J)
        h,ht,hx,hy=vectors(f,X1,Y1,p,J)
        Z,Zc,Zp=legendre(k,a,b,c)
        A=a**k/(N-3);B=b**k/(N-3)
        l=z@M;j=h@M
        zz=dot(z,l);hh=dot(h,j);zh=dot(z,j)
        value=A*zz+B*hh+2*Z*zh
        vals+=g*value
        gz=2*(A[:,None]*l+Z[:,None]*j)
        gh=2*(B[:,None]*j+Z[:,None]*l)
        grads[:,0]+=dg*value+g*(dot(gz,zt)+dot(gh,ht))
        grads[:,1]+=g*dot(gz,zu); grads[:,2]+=g*dot(gz,zv)
        grads[:,3]+=g*dot(gh,hx); grads[:,4]+=g*dot(gh,hy)
        if k:
            va+=g*(k*a**(k-1)/(N-3)*zz+2*zh*Zp*b)
            vb+=g*(k*b**(k-1)/(N-3)*hh+2*zh*Zp*a)
            vc+=2*g*zh*Zc
    grads[:,0]+=2*(u*v-t)*va+2*(x*y-t)*vb+(-2*t*w+u*y+v*x)*vc
    grads[:,1]+=2*(t*v-u)*va+(t*y-x)*vc
    grads[:,2]+=2*(t*u-v)*va+(t*x-y)*vc
    grads[:,3]+=2*(t*y-x)*vb+(t*v-u)*vc
    grads[:,4]+=2*(t*x-y)*vb+(t*u-v)*vc
    grads[:,5]+=(1-t*t)*vc
    return vals,grads
def index():
    for i,j in combinations(range(4),2):
        a,b=[k for k in range(4) if k not in (i,j)]
        yield [edge(i,j),edge(i,a),edge(j,a),edge(i,b),edge(j,b),edge(a,b)]
def eval_all(X,N,coeffs):
    V=np.zeros(len(X));G=np.zeros_like(X)
    if not coeffs:return V,G
    cols=list(index())
    for i in range(0,len(X),340):
        sl=slice(i,i+340)
        a=X[sl]
        v,g=piece(np.vstack([a[:,p] for p in cols]),N,coeffs)
        V[sl]=v.reshape(6,-1).sum(axis=0)
        for p,u in zip(cols,np.split(g,6)):
            G[sl,p]+=u
    return V,G
def check():
    from rootblocks import root_blocks
    rng=np.random.default_rng(5432)
    X=rng.uniform(-.5,.5,(753,6))
    w=rng.uniform(0.,100.,len(X))
    A,B,meta=root_blocks(X,43,9,0,w)
    Y=rng.normal(size=A.shape[1])
    cq=[(spec,L.T@b.mat(Y)@L) for b,(spec,L) in zip(B,meta)]
    V,G=eval_all(X,43,cq)
    d=rng.normal(size=X.shape)
    e=1e-6
    g0=(eval_all(X+e*d,43,cq)[0]-eval_all(X-e*d,43,cq)[0])/(2*e)
    den=max(abs(V).max(),1.e-8)
    print('root value error',abs(V-A@Y).max()/den,'root gradient error',abs(dot(G,d)-g0).max()/den)
    assert abs(V-A@Y).max()<den*1.e-8 and abs(dot(G,d)-g0).max()<den*1.e-6
if __name__=='__main__':check()
