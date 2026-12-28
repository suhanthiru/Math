"""Rational tensor paths. All actual recoupling uses exact integer/rational arithmetic."""
from functools import cache
from collections import defaultdict
from itertools import combinations
from math import gcd,lcm,prod,isqrt
from flint import fmpq as F, fmpz_mat as Mat
import numpy as np
from time import perf_counter

@cache
def dim(l):
    a=prod(l[i]-l[j]+j-i for i,j in combinations(range(len(l)),2))
    b=prod(j-i for i,j in combinations(range(len(l)),2))
    assert a%b==0
    return a//b

@cache
def weights(d,n):
    return [(n,)] if d==1 else [(i,)+p for i in range(n+1) for p in weights(d-1,n-i)]
@cache
def nexts(l,t):
    out=[]
    for a in weights(len(l),abs(t)):
        u=tuple(x+(y if t>0 else -y) for x,y in zip(l,a))
        high,low=(u,l) if t>0 else (l,u)
        if all(low[j]>=high[j+1] for j in range(len(l)-1)):out.append(u)
    return tuple(sorted(out))
@cache
def paths(l,types,last=None):
    if len(types)==0:return [()] if last is None or l==last else []
    if len(types)==1 and last is not None:
        return [(last,)] if last in nexts(l,types[0]) else []
    return [(u,)+p for u in nexts(l,types[0]) for p in paths(u,types[1:],last)]

@cache
def groups(d,types):
    D=defaultdict(list)
    for p in paths((0,)*d,types):D[p[-1]].append(p)
    return dict(sorted(D.items(),key=lambda kv:(len(kv[1]),kv[0])))

@cache
def closed(d,types):
    r=len(types)//2
    L=groups(d,types[:r]);R=groups(d,tuple(-t for t in types[r:][::-1]))
    Z=(0,)*d
    P=[(Z,)+p+q[-2::-1]+(Z,) for l,V in L.items() for p in V for q in R.get(l,[])]
    return P,{w:i for i,w in enumerate(P)}

def root(x):
    if isinstance(x,int):q=isqrt(x)
    else:q=F(isqrt(x.p),isqrt(x.q))
    assert q*q==x
    return q
@cache
def wt(l,u):
    i=next(i for i in range(len(l)) if l[i]!=u[i])
    s=u[i]-l[i]
    assert abs(s)==1
    J=range(i) if s>0 else range(i+1,len(l))
    H=F(1)
    for j in J:
        k=s*(l[j]-j-l[i]+i)
        H*=F(k,k-1)
    return H

@cache
def basic(l,u,v,s,t):
    # Rational adjacent swap on a path l->u->v.
    i=next(i for i in range(len(l)) if l[i]!=u[i])
    j=next(i for i in range(len(u)) if u[i]!=v[i])
    H=wt(l,u)*wt(u,v)
    w=tuple(x+y-z for x,y,z in zip(l,v,u))
    if s==t:
        a=F(1,s*(u[j]-j-l[i]+i))
        L=[(u,a)]
        if abs(a)<1:L.append((w,root((1-a*a)*H/(wt(l,w)*wt(w,v)))))
        return L
    if i!=j:return [(w,root(H/(wt(l,w)*wt(w,v))))]
    R=[]
    for w in nexts(l,t):
        j=next(i for i in range(len(l)) if l[i]!=w[i])
        a=1+s*(l[i]-i-l[j]+j)
        R.append((w,root(H*dim(u)*dim(w)/(wt(l,w)*wt(w,v)))/(dim(l)*a)))
    return R

def atoms(t):return ((1 if t>0 else -1),)*abs(t)
def exchange(a,b):
    for i in range(b):
        for j in range(a-1,-1,-1):yield i+j

@cache
def sym(l,t,v):
    # unit coefficient on lexicographically first elementary path
    s=1 if t>0 else -1
    P=paths(l,atoms(t),v)
    C={P[0]:F(1)}
    todo=[P[0]]
    while todo:
        w=todo.pop()
        for k in range(len(w)-1):
            G=basic(w[k-1] if k else l,w[k],w[k+1],s,s)
            if len(G)==1:
                assert G[0][1]==1
                continue
            a=G[0][1];u,b=G[1]
            x=w[:k]+(u,)+w[k+1:]
            y=C[w]*b/(1+a)
            if x in C:assert C[x]==y
            else:C[x]=y;todo.append(x)
    assert len(P)==len(C)
    norm=sum(C[w]**2*prod(wt(i,j) for i,j in zip((l,)+w,w)) for w in C)
    return C,norm

@cache
def norm(l,t,v):
    h=sym(l,t,v)[1]
    assert h*dim(v)==sym(v,-t,l)[1]*dim(l)
    return h

def pathnorm(d,types,path):
    return prod(norm(l,t,v) for l,t,v in zip(((0,)*d,)+path,types,path))
@cache
def norms(d,types):
    return {l:np.array([pathnorm(d,types,p) for p in V],object) for l,V in groups(d,types).items()}
def adj(a):return a.T

@cache
def fused(l,s,t,z):
    # Columns start in the symmetrized first/second register bases.
    U=[u for u,_ in paths(l,(s,t),z)]
    W=[w for w,_ in paths(l,(t,s),z)]
    p=len(U)
    signs=atoms(s)+atoms(t)
    C={}
    for j,u in enumerate(U):
        for a,x in sym(l,s,u)[0].items():
            for b,y in sym(u,t,z)[0].items():
                C[a+b]={j:x*y}
    for k in exchange(abs(s),abs(t)):
        D={}
        a,b=signs[k:k+2]
        for w,L in C.items():
            for v,y in basic(w[k-1] if k else l,w[k],w[k+1],a,b):
                u=w[:k]+(v,)+w[k+1:]
                if u in D:
                    R=D[u]
                    for j,x in L.items():R[j]=R.get(j,0)+x*y
                else:D[u]={j:x*y for j,x in L.items()}
        C=D
        signs=signs[:k]+(b,a)+signs[k+2:]
    M=np.zeros((p,p),object)
    # Read the coefficient on the distinguished elementary path of each output.
    for i,m in enumerate(W):
        key=min(sym(l,t,m)[0])+min(sym(m,s,z)[0])
        for j,y in C.get(key,{}).items():M[i,j]=y
    x=np.array([norm(l,s,u)*norm(u,t,z) for u in U],object)
    y=np.array([norm(l,t,w)*norm(w,s,z) for w in W],object)
    assert np.array_equal((M.T*y)@M,np.diag(x)),(l,s,t,z)
    return M

def order_changes(p):
    a=list(range(len(p)))
    for h,x in enumerate(p):
        for j in range(a.index(x)-1,h-1,-1):
            a[j],a[j+1]=a[j+1],a[j]
            yield j

def swap(T,j):return T[:j]+(T[j+1],T[j])+T[j+2:]
@cache
def kt(d,types,k):
    a,b=types[k:k+2]
    G=groups(d,types)
    H=groups(d,swap(types,k))
    A={}
    for l,V in G.items():
        J={w:i for i,w in enumerate(H[l])}
        M=np.zeros((len(V),len(V)),object)
        for i,p in enumerate(V):
            v=p[k-1] if k else (0,)*d
            z=p[k+1]
            x=paths(v,(a,b),z).index((p[k],z))
            for j,(y,_) in enumerate(paths(v,(b,a),z)):
                M[J[p[:k]+(y,)+p[k+1:]],i]=fused(v,a,b,z)[j,x]
        A[l]=M
    return A

@cache
def arrange(d,types,p):
    L={l:np.eye(len(A),dtype=object) for l,A in groups(d,types).items()}
    for k in order_changes(p):
        T=kt(d,types,k)
        L={l:T[l]@L[l] for l in L}
        types=swap(types,k)
    return L

def den(x):
    if isinstance(x,int):return 1
    return int(x.denominator)
def integer(M):
    g=lcm(*(den(v) for v in M.flat))
    return Mat(M.shape[0],M.shape[1],[int(v*g) for v in M.flat]),g
@cache
def pairs(d,T,k):
    a,b=T[k:k+2]
    P,I=closed(d,T)
    Q,J=closed(d,swap(T,k))
    # For each small recoupling, collect input and output index arrays.
    L=defaultdict(list)
    for j,w in enumerate(P):
        l=w[k];z=w[k+2]
        if w[k+1]!=paths(l,(a,b),z)[0][0]:continue
        inp=tuple(I[w[:k+1]+(v,)+w[k+2:]] for v,_ in paths(l,(a,b),z))
        out=tuple(J[w[:k+1]+(v,)+w[k+2:]] for v,_ in paths(l,(b,a),z))
        L[l,z].append((inp,out))
    A=[]
    for (l,z),groups0 in L.items():
        X=np.array(groups0)
        M=fused(l,a,b,z)
        A.append((X[:,0,:],X[:,1,:],M))
        if paths.cache_info().currsize>80000:paths.cache_clear()
    assert sum(a.size for a,b,m in A)==len(P)==len(Q)
    return A

def move(V,d,T,p):
    X=V
    assert len(X)==len(closed(d,T)[0])
    for k in order_changes(p):
        W=np.empty_like(X)
        for I,J,M in pairs(d,T,k):
            if len(M)==1 and M[0,0]==1:W[J]=X[I]
            else:W[J]=M@X[I]
        X=W
        T=swap(T,k)
    return X,T

def pt_indices(t):
    p=[i for i,h in enumerate(t) if h>0]+[i for i,h in enumerate(t) if h<0]
    z=list(range(2*len(t)))
    for i,j in enumerate(p):
        k=j if t[j]>0 else 2*len(t)-1-j
        z[i]=k;z[2*len(t)-1-i]=2*len(t)-1-k
    return tuple(z)
def inverse(p):return tuple(p.index(i) for i in range(len(p)))
def oriented(t,n):return tuple(n if c>0 else -n for c in sorted(t,key=lambda c:c<0))
def pt(X,n,col,back=False):
    r=len(col);p=pt_indices(col)
    if back:p=inverse(p)
    for d,k in [(3,n),(2,1)]:
        t=oriented(col,k) if back else (k,)*r
        u=oriented(col,k) if not back else (k,)*r
        V,T=move(X,d,t+tuple(-v for v in t[::-1]),p)
        assert T[:r]==u
        X=V.T.copy()
    return X

def coeff(d,T):return sum(len(a)**2 for a in groups(d,T).values())
def offsets(d,T):
    k=0
    for l,V in groups(d,T).items():
        h=len(V)
        yield l,slice(k,k+h*h),h
        k+=h*h
def view(X,n,c):
    A=oriented(c,n);B=oriented(c,1)
    for l,i,r in offsets(3,A):
        for q,j,s in offsets(2,B):
            yield (l,q),X[i,j].reshape(r,r,s,s).transpose(0,2,1,3).reshape(r*s,r*s)

def compose(Z,n,c):
    A=oriented(c,n);B=oriented(c,1)
    X=np.zeros((coeff(3,A),coeff(2,B)),object)
    for l,i,r in offsets(3,A):
        for q,j,s in offsets(2,B):
            if (l,q) in Z:
                X[i,j]=Z[l,q].reshape(r,s,r,s).transpose(0,2,1,3).reshape(r*r,s*s)
    return X
def tofloat(X,n,c):
    # Vectorized expansion in Hilbert-Schmidt orthonormal invariants
    Z=np.array(X,float)
    for d,t in [(3,n),(2,1)]:
        T=oriented(c,t)
        h=norms(d,T)
        L=np.concatenate([np.sqrt(np.array(np.outer(h[l],h[l])*dim(l),float)).ravel() for l,i,r in offsets(d,T)])
        Z=(Z*L[:,None]).T
    return Z

