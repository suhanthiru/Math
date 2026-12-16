"""Conditional rooted matrices at every distinct edge value (discovery only).
For each parity use s^i*d^j, i+j <= degree-k where s=u+v, d=u-v.
The solid degree-k zonal polynomial lives in dimension 3, or 4 at t=-1.
"""
import sys
from support import load,save,BASE,coalesce
from model import Block
from localize import legs
from condition import transform_matrix
from grid import valid
import numpy as np

def basis(t,k,sign,degree):
    return [(i,j) for j in range(sign,degree-k+1,2)
                  for i in range(1 if t==-1 else degree-k-j+1)]
def radial(a,b,c,dim,k):
    if k==0:return np.ones_like(c)
    A=np.ones_like(c);B=c
    for i in range(1,k):
        A,B=B,((2*i+dim-2)*c*B-i*a*b*A)/(i+dim-2)
    return B

def data(X):
    ts=[];pts=[];src=[]
    for t,((u,v),(l,h)),r in legs([None,None,None,X],4):
        ts.append(t)
        pts.append(np.column_stack([u+v,u-v,l+h,l-h,r]))
        src.append(np.arange(len(X)))
    t=np.concatenate(ts)
    ii=t.argsort(kind='stable')
    T,ind=np.unique(t[ii],return_index=True)
    Y=np.vstack(pts)[ii]
    ix=np.concatenate(src)[ii]
    for val,a,b in zip(T,ind,[*ind[1:],len(ii)]):
        yield float(val),ix[a:b],Y[a:b].T
def form(Y,t,N,k,B):
    s,d,v,h,r=Y
    a=0. if t==-1 else 1./(2+2*t)
    b=1./(2-2*t)
    p=1-a*s*s-b*d*d
    q=1-a*v*v-b*h*h
    u=r-a*s*v-b*d*h
    e=radial(p,q,u,4 if t==-1 else 3,k)
    R=np.array([s**i*d**j for i,j in B]).T
    S=np.array([v**i*h**j for i,j in B]).T
    diag=p[:,None,None]**k*R[:,:,None]*R[:,None,:]+q[:,None,None]**k*S[:,:,None]*S[:,None,:]
    cr=(N-3)*e[:,None,None]*(R[:,:,None]*S[:,None,:]+S[:,:,None]*R[:,None,:])
    return diag,diag+cr

def make(X,N,v,degree,start=0,build=True):
    cells=list(data(X))
    blocks=[];pieces=[];bad=[];meta=[]
    n=start
    for t,I,Y in cells:
        for k in range(degree+1):
            for sign in range(2):
                B=basis(t,k,sign,degree)
                if not B:continue
                b=Block(('slice',t,k,sign),B,n)
                n=b.end;blocks.append(b)
                D,Z=form(Y,t,N,k,B)
                M=np.einsum('i,ijk->jk',v[I],Z)
                T=np.einsum('i,ijk->jk',v[I],D)
                # Scale by the diagonal terms. For near-singular inputs
                # use a regularized correlation matrix as a heuristic.
                sc=1/np.sqrt(np.maximum(np.diag(T),1.e-7))
                L=np.linalg.solve(np.linalg.cholesky(sc[:,None]*T*sc+1e-6*np.eye(b.dim)),np.diag(sc))
                ev=np.linalg.eigvalsh(L@M@L.T)[0]
                if ev<=0:bad.append((float(ev),t,k,sign))
                # A very thin initial bin can have a large signed cross
                # moment. Bound only the initial violation, not the data.
                if ev<-.4:L/=np.sqrt(-ev/.4)
                if build:pieces.append((I,b.vec(L@Z@L.T)))
                meta.append((t,k,sign,L))
    print('angular slices',len(cells),'blocks',len(blocks),'variables',n-start,'failing',len(bad),flush=True)
    if bad:
        from collections import Counter
        print('violations',Counter((k,s) for v,t,k,s in bad),'worst',sorted(bad)[:3],flush=True)
    if not build:return bad
    A=np.zeros((len(X),n-start))
    for b,(I,P) in zip(blocks,pieces):
        np.add.at(A[:,b.pos-start:b.end-start],I,P)
    return A,blocks,meta

def extend(source,out,D,mode):
    xs,w=load(BASE/'scratch'/(source+'.npz'))
    X=xs[-1]
    assert np.all(X*D==np.rint(X*D))
    rows=[]
    for ti in range(-D,D//2+1):
        t=ti/D
        a=2**int(np.floor(np.log2(np.sqrt((1+t)/8)))) if t>-1 else 0
        a=max(1./D,min(a,.25)) if a>0 else a
        b=.25
        # For z and w with equal root heights, their transverse Gram
        # product is at least zero. These create positive diagonal coverage.
        pts=[(0,0),(a,a),(.25,-.25)]
        if mode>=2:
            pts+=[(-a,-a),(a+b,a-b),(-a+b,-a-b),(.125,-.125)]
        for i,j in pts:
            rows.append([t,i,i,j,j,.5])
            if mode>=2:rows.append([t,i,-i,j,-j,-1.])
    Z=np.unique(np.asarray(rows),axis=0)
    Z=Z[valid(np.rint(Z*D).astype(np.int64),D)]
    assert np.all(Z*D==np.rint(Z*D))
    xs[-1]=np.vstack([X,Z])
    w=np.r_[w,np.full(len(Z),.01)]
    xs,w=coalesce(xs,w)
    print('added',len(Z),'distinct',len(xs[3])-len(X),flush=True)
    save(BASE/'scratch'/(out+'.npz'),xs,w)

if __name__=='__main__':
    if sys.argv[1]=='extend':
        extend(sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]))
    else:
        with np.load(sys.argv[1]) as f:
            X=f['x4'];v=f['w'][-len(X):]
        make(X,43,v,int(sys.argv[2]),build=False)
