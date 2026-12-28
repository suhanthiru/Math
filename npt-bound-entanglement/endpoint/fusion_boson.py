"""Numerical path basis for tensors of symmetric powers and their duals."""
from functools import cache
from collections import defaultdict,Counter
from itertools import product,combinations
from math import sqrt,prod,comb
from pathlib import Path
import numpy as np
from scipy import sparse as sp,linalg as la
from time import perf_counter

@cache
def dim(l):
    return round(prod((l[i]-l[j]+j-i)/(j-i) for i,j in combinations(range(len(l)),2)))

@cache
def weights(d,n):
    if d==1:return [(n,)]
    return [(j,)+p for j in range(n+1) for p in weights(d-1,n-j)]

@cache
def nexts(l,t):
    # positive t means Sym^t, negative t its dual.
    step=1 if t>0 else -1
    out=[]
    for a in weights(len(l),abs(t)):
        u=tuple(x+step*y for x,y in zip(l,a))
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
def fundamental(l,u,v,s,t):
    # input l -> u -> v with sign sequence (s,t). Output list (middle, amplitude).
    i=next(i for i in range(len(u)) if l[i]!=u[i])
    j=next(i for i in range(len(u)) if u[i]!=v[i])
    if s==t:
        h=s*(u[j]-j-l[i]+i)
        a=1./h
        if abs(h)==1:return [(u,a)]
        m=tuple(x+y-z for x,y,z in zip(l,v,u))
        return [(u,a),(m,sqrt(1-a*a))]
    if i!=j:return [(tuple(x+y-z for x,y,z in zip(l,v,u)),1.)]
    z=[]
    for w in nexts(l,t):
        k=next(k for k in range(len(l)) if l[k]!=w[k])
        h=1+s*(l[i]-i-l[k]+k)
        a=sqrt(dim(u)*dim(w))/(dim(l)*h)
        z.append((w,a))
    return z

@cache
def atom_paths(l,z,signs):
    J=paths(l,signs,z)
    return J,{w:i for i,w in enumerate(J)}

def interchange(V,l,z,signs,k):
    s,t=signs[k:k+2]
    new=signs[:k]+(t,s)+signs[k+2:]
    P,I=atom_paths(l,z,signs);Q,J=atom_paths(l,z,new)
    assert len(P)==len(Q)
    A=[];B=[];C=[]
    for a,w in enumerate(P):
        for m,x in fundamental(w[k-1] if k else l,w[k],w[k+1],s,t):
            b=J[w[:k]+(m,)+w[k+1:]]
            A.append(b);B.append(a);C.append(x)
    T=sp.csr_matrix((C,(A,B)),shape=(len(Q),len(P)))
    return T@V,new

def test_braid(d,r):
    rng=np.random.default_rng(475)
    count=0
    for _ in range(r):
        l=tuple(sorted(map(int,rng.integers(-9,9,size=d)),reverse=True))
        for signs in product((1,-1),repeat=3):
            for z in {p[-1] for p in paths(l,signs)}:
                m=len(paths(l,signs,z))
                def run(S):
                    v=np.eye(m);w=signs
                    for k in S:v,w=interchange(v,l,z,w,k)
                    return v
                a=run([0,1,0]);b=run([1,0,1])
                assert la.norm(a-b)<1e-12,(l,signs,z,a,b)
                assert la.norm(a@a.T-np.eye(m))<1e-12
                count+=1
    print('braid and isometry',d,r,count,flush=True)

@cache
def sym(l,t,z):
    s=1 if t>0 else -1
    types=(s,)*abs(t)
    P,I=atom_paths(l,z,types)
    a=np.zeros(len(P));a[0]=1.
    todo=[0]
    while todo:
        i=todo.pop()
        w=P[i]
        for j in range(len(w)-1):
            D=fundamental(w[j-1] if j else l,w[j],w[j+1],s,s)
            if len(D)<2:
                assert D[0][1]>0
                continue
            m,b=D[1]
            k=I[w[:j]+(m,)+w[j+1:]]
            x=a[i]*(1-D[0][1])/b
            if a[k]==0:
                a[k]=x;todo.append(k)
            else:assert abs(a[k]-x)<1e-10*max(1,x)
    assert min(a)>0
    return list(zip(P,a/la.norm(a)))

@cache
def isometry(l,s,t,z):
    signs=atoms(s)+atoms(t)
    L,J=atom_paths(l,z,signs)
    M=paths(l,(s,t),z)
    B=np.zeros((len(L),len(M)))
    for j,(u,_) in enumerate(M):
        for p,x in sym(l,s,u):
            for q,y in sym(u,t,z):B[J[p+q],j]=x*y
    return B
def atoms(t):return ((1 if t>0 else -1),)*abs(t)
def interchange_indices(a,b):
    for i in range(b):
        for j in range(a-1,-1,-1):yield j+i

@cache
def fused(l,s,t,z):
    B=isometry(l,s,t,z)
    signs=atoms(s)+atoms(t)
    for k in interchange_indices(abs(s),abs(t)):
        B,signs=interchange(B,l,z,signs,k)
    A=isometry(l,t,s,z)
    C=A.T@B
    assert np.max(np.abs(C.T@C-np.eye(len(C))))<1.e-10
    C[abs(C)<1.e-13]=0.
    return C

def test_fused(d,n,r=1):
    rng=np.random.default_rng(4130)
    tic=perf_counter()
    for _ in range(r):
        l=tuple(sorted(map(int,rng.integers(-4,4,size=d)),reverse=True))
        for s,t in product([n,-n],repeat=2):
            count=0
            for z in {p[-1] for p in paths(l,(s,t))}:
                C=fused(l,s,t,z);D=fused(l,t,s,z)
                assert la.norm(C.T-D)<1.e-10
                count+=1
            print('fused',l,s,t,count,'elapsed',perf_counter()-tic,flush=True)
            clear_atoms()
def clear_atoms():
    atom_paths.cache_clear();isometry.cache_clear();paths.cache_clear()
if __name__=='__main__':
    test_braid(2,2);test_braid(3,3)
    test_fused(3,2)

@cache
def grouped(d,types):
    Z=(0,)*d
    D=defaultdict(list)
    for p in paths(Z,types):D[p[-1]].append(p)
    return dict(sorted(D.items(),key=lambda pair:(len(pair[1]),pair[0])))

@cache
def invpaths(d,types):
    m=len(types)//2
    L=grouped(d,types[:m])
    R=grouped(d,tuple(-v for v in types[m:][::-1]))
    zero=(0,)*d
    A=[(zero,)+p+q[-2::-1]+(zero,) for l,I in L.items() for p in I for q in R.get(l,[])]
    return A,{w:i for i,w in enumerate(A)}
@cache
def braidstep(d,types,k):
    a=types[k];b=types[k+1]
    new=types[:k]+(b,a)+types[k+2:]
    V,I=invpaths(d,types)
    W,J=invpaths(d,new)
    assert len(V)==len(W)
    blocks=defaultdict(list)
    for i,p in enumerate(V):blocks[(p[k],p[k+2])].append((p,i))
    i=[];j=[];v=[]
    for (l,z),G in blocks.items():
        R=[u for u,_ in paths(l,(a,b),z)]
        S=[u for u,_ in paths(l,(b,a),z)]
        C=fused(l,a,b,z)
        assert C.shape==(len(S),len(R))
        for p,u in G:
            h=R.index(p[k+1])
            for r,w in enumerate(S):
                if C[r,h]:
                    y=J[p[:k+1]+(w,)+p[k+2:]]
                    i.append(y);j.append(u);v.append(C[r,h])
        if isometry.cache_info().currsize>80:clear_atoms()
    T=sp.csr_matrix((v,(i,j)),shape=(len(W),len(V)))
    return T
def reorder(d,types,p):
    # p lists old positions in the desired order
    order=list(range(len(p)));M=None
    for target,x in enumerate(p):
        for k in range(order.index(x)-1,target-1,-1):
            L=braidstep(d,types,k)
            M=L if M is None else L@M
            order[k],order[k+1]=order[k+1],order[k]
            types=types[:k]+(types[k+1],types[k])+types[k+2:]
    if M is None:return sp.eye(len(invpaths(d,types)[0]),format='csr')
    return M

@cache
def channels(d,n,r,pt):
    T=(n,)*r+(-n,)*r
    p=list(range(2*r))
    for i in pt:p[i],p[2*r-1-i]=p[2*r-1-i],p[i]
    H=reorder(d,T,tuple(p))
    P=grouped(d,tuple(T[i] for i in p[:r]))
    assert sum(len(g)**2 for g in P.values())==H.shape[0]
    return H,P

def benchmark(d,n,r):
    t=perf_counter()
    for k in range(r):
        pt=tuple(range(r-k,r))
        H,P=channels(d,n,r,pt)
        x=np.random.default_rng(1123).normal(size=H.shape[1])
        print('pt',pt,'shape',H.shape,'nonzeros',H.nnz,'maximum',max(map(len,P.values())),
              'err',la.norm(H.T@(H@x)-x),'elapsed',perf_counter()-t,flush=True)
