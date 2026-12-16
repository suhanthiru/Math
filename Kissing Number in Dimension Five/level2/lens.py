"""Four-point constraints from the joint counts at two marked sites.

The near-contact test uses t >= 999 / 2000. Contact distances
to a pair of roots give two integers A,B and their intersection J.
Only symmetric moments up to order 2 are visible. The hull generation
here is exploratory. lenscheck.py independently enumerates every allowed
triple of integers before accepting any selected inequality.
"""
from itertools import combinations
from math import comb,gcd,lcm
from fractions import Fraction as Q
import numpy as np
from scipy.spatial import ConvexHull
from functools import lru_cache
from pathlib import Path
import sys,json
A=Q(999,2000)
BOUNDS={A:14,Q(12,25):15,Q(23,50):16}
E=list(combinations(range(4),2))
def parameters(t,mode=0,A=A):
    t=Q(float(t))
    maximum=BOUNDS[A]-int(t>=A)
    if t<4*A*A-1:
        # Projection onto x+y and the squared norm of the sum.
        k=int((1+t)/(4*A*A-1-t))
        k=min(4,k)
    elif mode:
        s=(1+t-4*A*A)/(1+2*t)
        if s>Q(41,125):raise ValueError('angular range')
        k=6 if s<=Q(1,5) else (7 if s<=Q(251,1000) else 8)
    else:k=maximum
    return maximum,min(maximum,k)
def point(a,b,j):
    return (1,a+b,j,comb(a,2)+comb(b,2),a*b,(a+b)*j,comb(j,2))
def vertices(u,k):
    return np.unique([point(a,b,j) for j in range(k+1)
                      for a in range(j,u+1) for b in {j,a,a+1,u} if b<=u],axis=0)
def integers(eq):
    # Convert supporting normal vector to primitive small integers.
    unit=eq/max(abs(eq))
    h=np.abs(unit)>1.e-8
    fractions=[Q(float(a)).limit_denominator(200000) if b else Q(0) for a,b in zip(unit,h)]
    d=lcm(*(v.denominator for v in fractions))
    if d>=10**7:return None
    return [int(v*d) for v in fractions]
@lru_cache(None)
def normals(u,k):
    rows=vertices(u,k)
    ix=[1,3,4]
    if k>0:ix+=[2,5]
    if k>1:ix+=[6]
    P=rows[:,ix]
    hull=ConvexHull(P)
    H=-hull.equations
    new=np.unique(np.round(H/np.max(abs(H),axis=1)[:,None],8),axis=0,return_index=True)[1]
    out=[]
    for h in H[new]:
        z=integers(h)
        if z is None:continue
        v=np.zeros(7,np.int64);v[ix]=z[:-1];v[0]=z[-1]
        y=rows@v
        if y.min()==0 and y.max()>0:out.append(v)
    result=np.unique(np.array(out),axis=0)
    print('limits',u,k,'vertices',P.shape,'facets',len(new),'reconstructed',len(result),flush=True)
    return result

def unroll(X,n,cap=float(A)):
    # Vector of conditional moments, averaged by the 6 root pairs in this row.
    # Sum doubles to get integer evaluations, including the intersections.
    m=n-2
    for x,y in E:
        z,w=[j for j in range(4) if j not in (x,y)]
        def col(a,b):return X[:,E.index(tuple(sorted([a,b])))]
        p,q,u,v=[(col(i,j)>=cap).astype(np.int64) for i,j in [(x,z),(y,z),(x,w),(y,w)]]
        f=p*q;g=u*v
        t=col(x,y)
        mu=m*(f+g)
        H=np.column_stack([np.full(len(t),2,np.int64),
                  m*(p+q+u+v),mu,m*(m-1)*(p*u+q*v),
                  mu+m*(m-1)*(p*v+q*u),
                  2*mu+m*(m-1)*((p+q)*g+(u+v)*f),
                  m*(m-1)*f*g])
        yield t,H
def moments(X,w,N=43,cut=A):
    T,I=np.unique(X.ravel(),return_inverse=True)
    V=np.zeros((len(T),7))
    for t,H in unroll(X,N,float(cut)):
        idx=np.searchsorted(T,t)
        np.add.at(V,idx,w[:,None]*H)
    return T,V/(12*w.sum())
def search(X,w,mode=0,N=43,out='',limit=24,cut=A):
    T,V=moments(X,w,N,cut)
    denom=np.maximum(V[:,0],1.e-30)
    par=[parameters(t,mode,cut) for t in T]
    words=[];forced=[]
    for P in sorted(set(par)):
        I=np.array([p==P for p in par])
        U,K=P
        B=normals(U,K)
        Y=V[I]@B.T
        lo=T[I].min()
        hi=T[I].max()
        incident=[
            [2*U,-1,0,0,0,0,0], # 2U-A-B
            [U**2,-U,0,0,1,0,0], # (U-A)(U-B)
            [2*U**2,1-2*U,0,2,0,0,0], # sum of squares of defects
            [0,U-1,0,-2,0,0,0],
            [0,0,2*U,0,0,-1,0],
            [U*2*K,-K,-U*2,0,0,1,0],
            [0,0,K-1,0,0,0,-2],
            [2*U*K,-K,0,0,0,0,0],
            [K,0,-1,0,0,0,0]]
        if K>1:incident+=[[j*(j+1)//2,0,-j,0,0,0,1] for j in range(1,K)]
        for h in incident:
            a=vertices(U,K)@h
            if a.min()<0:raise ValueError(h)
            if a.max()==0:continue
            if a.min()>0:continue
            forced.append([float(lo),float(hi),U,K,h])
        hit=np.any(Y<-1.e-11,axis=1)
        print('limits',P,'bad',sum(hit),'of',sum(I),'conditional J range',np.round([np.min(V[I,2]/denom[I]),np.max(V[I,2]/denom[I])],3),flush=True)
        scale=np.maximum(abs(vertices(U,K)@B.T).max(axis=0),1)
        rank=np.minimum(0,Y).sum(0)/scale
        print('worst unconditional',np.round(rank.min(),7),'all summed',np.round((Y.sum(0)/scale).min(),7),flush=True)
        def append(k,a,b,val):
            if val<-1.e-10:words.append((val,k.tolist(),float(a),float(b),P))
        for j in np.where(rank<-1.e-10)[0]:
            neg=np.where(Y[:,j]<-1.e-10)[0]
            if not len(neg):continue
            t=T[I]
            append(B[j],lo,hi,Y[:,j].sum()/scale[j])
            # Find the most violated contiguous interval.
            prefix=np.r_[0.,np.cumsum(Y[:,j])]
            a=int(np.argmax(prefix)-0)
            best,i=0,0
            for q in range(1,len(prefix)):
                score=prefix[q]-prefix[i]
                if score<best:best=score;a=i;b=q-1
                if prefix[q]>prefix[i]:i=q
            if best<0:append(B[j],t[a],t[b],best/scale[j])
    keys={}
    for v,h,l,r,p in sorted(words):
        lab=(l,r,*h)
        keys[lab]=[l,r,*p,h]
    # Select inequalities with distinct normal vectors, first by violation.
    outlist=[];seen=set();amount={}
    for l,r,u,k,h in forced+list(keys.values()):
        g=gcd(*(abs(x) for x in h))
        h=[a//g for a in h]
        key=(u,k,*h)
        if key in seen or amount.get((u,k),0)>=limit:continue
        seen.add(key)
        amount[u,k]=amount.get((u,k),0)+1
        outlist.append([l,r,u,k,h])
    print('selected',len(outlist),amount,flush=True)
    print('violating inequalities',len(keys),'worst',sorted(words)[:4],flush=True)
    if out:
        Path(out).write_text(json.dumps(outlist if cut==A else dict(cut=str(cut),tests=outlist),indent=1))
    return outlist


def columns(X,w,N,path,tot,return_metric=False):
    constraints=json.loads(Path(path).read_bytes())
    cut=A
    if isinstance(constraints,dict):
        cut=Q(constraints['cut']);constraints=constraints['tests']
    n=len(constraints)
    # Compute only the matrix product needed for the current subset of rows.
    T=np.unique(X)
    M=np.zeros((len(T),7,n))
    div=np.empty(n)
    for i,(l,r,u,k,h) in enumerate(constraints):
        if (u,k)!=parameters(l,1,cut) or (u,k)!=parameters(r,1,cut):raise ValueError('wrong interval')
        raw=vertices(u,k)@h
        if raw.min()<0 or not raw.max():raise ValueError('sign')
        M[(l<=T)&(T<=r),:,i]=h
        div[i]=float(raw.max())
    R=np.zeros((len(X),n))
    for t,Y in unroll(X,N,float(cut)):
        idx=np.searchsorted(T,t)
        J=idx.argsort();a=0
        for i,b in enumerate(np.cumsum(np.bincount(idx,minlength=len(T)))):
            if b>a:R[J[a:b]]+=Y[J[a:b]]@M[i]
            a=b
    R/=12*tot*div
    active=np.any(R,axis=0)
    # Zero support indicates a boundary equality. It would not admit
    # a strictly positive margin in the discovery program.
    if not active.all():print('skipping zero columns',np.flatnonzero(~active),flush=True)
    R=R[:,active]
    base=w@R
    print('lens inequalities',len(base),'initial minimum',min(base),'negative',sum(base<0),flush=True)
    scale=np.maximum.reduce([abs(base)*2,.04*(w@abs(R)),np.full(len(base),1.e-5)])
    if return_metric:
        return R/scale,T,M[:,:,active]/(12*tot*div[active]*scale),float(cut)
    return R/scale
if __name__=='__main__':
    f=sys.argv[1];mode=int(sys.argv[2])
    if f=='hull':
        for k in [0,1,2,3,4,6,7,14]:normals(14,k)
        sys.exit()
    a=np.load(f,allow_pickle=False)
    X=a['x4'];w=a['w'][-len(X):]
    search(X,w,mode,out=sys.argv[3] if len(sys.argv)>3 else '',cut=Q(sys.argv[4]) if len(sys.argv)>4 else A)
