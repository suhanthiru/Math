"""Exact permutation and partially transposed permutation algebras for r<=5.

Local paths merely propose matrices. Diagram multiplication, adjoints, traces
and surjectivity are checked over Q after a diagonal similarity. This avoids
an assumption about Clebsch-Gordan signs or path normalization.
"""
from fractions import Fraction as F
from functools import cache
from math import prod,isqrt
from itertools import permutations,combinations,product
from collections import defaultdict,deque
from time import perf_counter
from flint import fmpq_mat as Mat,fmpq
import numpy as np

def q(x):return fmpq(x.numerator,x.denominator)
def frac(x):return F(int(x.p),int(x.q))
def exact_sqrt(a):
    x,y=isqrt(a.numerator),isqrt(a.denominator)
    assert x*x==a.numerator and y*y==a.denominator
    return F(x,y)
def sfint(x):
    assert x>0
    p=2
    while p*p<=x:
        while x%(p*p)==0:x//=p*p
        p+=1
    return x
def sf(a):return sfint(a.numerator*a.denominator)
def rad(x):
    # signed positive or negative square root of abs(x) to an exactly
    # truncated 64-bit absolute grid followed by binary64 rounding.
    if not x:return 0.
    n,d=x.numerator,x.denominator
    y=isqrt((abs(n)<<128)//d)
    return (-y if n<0 else y)/float(1<<64)

@cache
def dim(l):
    t=prod(F(l[i]-l[j]+j-i,j-i) for i,j in combinations(range(len(l)),2))
    assert t>0 and t.denominator==1
    return int(t)
@cache
def paths(d,r,c=0):
    steps=[1]*(r-c)+[-1]*c
    L=[()]
    for s in steps:
        out=[]
        for t in L:
            a=t[-1] if t else (0,)*d
            for i in (range(d-1,-1,-1) if s>0 else range(d)):
                x=a[:i]+(a[i]+s,)+a[i+1:]
                if sorted(x,reverse=True)==list(x):out.append(t+(x,))
        L=out
    g=defaultdict(list)
    for t in L:g[t[-1]].append(t)
    return dict(sorted(g.items(),key=lambda p:(len(p[1]),p[0])))
def gen_paths(d,r,c,L):
    # Each tuple gives row,column,sign,squared magnitude.
    zero=(0,)*d
    K={p:i for i,p in enumerate(L)}
    out=[]
    for k in range(r-1):
        u=1 if k<r-c else -1
        v=1 if k+1<r-c else -1
        terms=[]
        for j,p in enumerate(L):
            a=p[k-1] if k else zero
            b=p[k];e=p[k+1]
            if u==v:
                s=next(i for i in range(d) if a[i]!=b[i])
                t=next(i for i in range(d) if e[i]!=b[i])
                h=u*(b[t]-t-a[s]+s)
                m=F(1,h*h)
                terms.append((j,j,1 if h>0 else -1,m))
                if m<1:
                    b1=tuple(x+y-z for x,y,z in zip(a,e,b))
                    i=K[p[:k]+(b1,)+p[k+1:]]
                    terms.append((i,j,1,1-m))
            elif a==e:
                for i,o in enumerate(L):
                    if p[:k]==o[:k] and p[k+1:]==o[k+1:]:
                        terms.append((i,j,1,F(dim(b)*dim(o[k]),dim(a)**2)))
        out.append(terms)
    w=[1]+[0]*(len(L)-1)
    for t in range(len(L)):
        for terms in out:
            for i,j,s,a in terms:
                if w[j]:
                    z=sf(a*w[j])
                    assert w[i] in (0,z)
                    w[i]=z
    assert min(w)>0
    ops=[]
    for terms in out:
        X=Mat(len(w),len(w))
        for i,j,s,a in terms:
            b=s*exact_sqrt(a*w[j]/w[i])
            X[i,j]=q(b)
        ops.append(X)
    return ops,w
def swap(r,k):
    p=list(range(r));p[k],p[k+1]=p[k+1],p[k]
    return tuple(p)
def cycles(p):
    ix=set(p);v=0
    while ix:
        i=ix.pop();v+=1
        while p[i] in ix:
            i=p[i];ix.remove(i)
    return v
@cache
def product_diagram(l,h,c):
    r=len(l)
    p=list(range(3*r))
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    def merge(i,j):p[root(i)]=root(j)
    for a,t in enumerate([l,h]):
        for i,j in enumerate(t):
            merge((a+1-(i>=r-c))*r+i,(a+(j>=r-c))*r+j)
    # Restore the untransposed external indices.
    top=[root(j+(j>=r-c)*2*r) for j in range(r)]
    bot=[root(i+(i<r-c)*2*r) for i in range(r)]
    assert len(set(top))==r and set(top)==set(bot)
    loops=len({root(i+r) for i in range(r)}-set(top))
    return tuple(top.index(j) for j in bot),loops

class Local:
    def __init__(self,d,r,c):
        self.d=d;self.r=r;self.c=c
        self.P=tuple(permutations(range(r)))
        self.groups=b=paths(d,r,c)
        self.L=tuple(b)
        self.ranges={}
        self.w={}
        gen={}
        self.sc=[]
        self.tags=[]
        for l,p in b.items():
            g,w=gen_paths(d,r,c,p)
            self.w[l]=w
            gen[l]=g
            a=len(self.sc)
            m=len(p)
            for i,j in product(range(m),repeat=2):
                self.sc.append(F(dim(l)*w[i],w[j]))
                self.tags.append((l,i,j))
            self.ranges[l]=slice(a,len(self.sc))
        self.n=len(self.sc)
        eye={l:Mat(np.eye(len(p),dtype=int).tolist()) for l,p in b.items()}
        S={self.P[0]:eye}
        todo=deque([self.P[0]])
        while todo:
            t=todo.popleft()
            for h in range(r-1):
                u,z=product_diagram(swap(r,h),t,c)
                for l in b:
                    X=gen[l][h]*S[t][l]
                    if u in S:assert X==S[u][l]*(d**z)
                if u not in S:
                    S[u]={l:(gen[l][h]*S[t][l])/(d**z) for l in b}
                    todo.append(u)
        assert len(S)==len(self.P)
        for p in self.P:
            inv=tuple(p.index(i) for i in self.P[0])
            assert sum(sum(S[p][l][i,i] for i in range(len(b[l])))*dim(l) for l in b)==d**cycles(p)
            for l,X in S[p].items():
                w=self.w[l];Y=S[inv][l]
                for i,j in product(range(len(w)),repeat=2):
                    assert X[i,j]*w[i]==Y[j,i]*w[j]
        M=Mat([[x for l in b for x in S[p][l].entries()] for p in self.P]).transpose()
        assert M.rank()==self.n
        self.M=M
        self.S=S
        self.fgen=[{l:self.matrix(l,swap(r,j)) for l in b} for j in range(r-1)]
    def matrix(self,l,p):
        X=self.S[p][l]
        w=self.w[l]
        def a(i,j):
            z=frac(X[i,j])
            return rad(z*abs(z)*w[i]/w[j])
        return np.array([[a(i,j) for j in range(len(w))] for i in range(len(w))])
    def crossing(self,A):
        # Normalized HS chart of self -> normalized HS chart of A.
        assert self.n==A.n and (self.r,self.d)==(A.r,A.d)
        T=A.M*self.M.transpose()*(self.M*self.M.transpose()).inv()
        assert T*self.M==A.M
        def diag(s):
            v=Mat(len(s),len(s))
            for i,g in enumerate(s):v[i,i]=q(g)
            return v
        assert T.transpose()*diag(A.sc)*T==diag(self.sc)
        B=np.zeros((self.n,self.n))
        for i,j in product(range(self.n),repeat=2):
            if T[i,j]:
                v=frac(T[i,j])
                z=v*abs(v)*A.sc[i]/self.sc[j]
                assert abs(z)<=1
                B[i,j]=rad(z)
                assert B[i,j]!=0
        return B

@cache
def model(d,r,c=0):return Local(d,r,c)
@cache
def crossing(d,r,c):
    return model(d,r,c).crossing(model(d,r,0))

@cache
def prefix(d,r):
    # In orthonormal paths, every prefix operator must be ordinary
    # block diagonal with the indicated parent matrix and order.
    assert r>=2
    A=model(d,r)
    H=model(d,r-1)
    out={}
    for l,P in A.groups.items():
        K=defaultdict(list)
        for j,p in enumerate(P):
            assert p[:-1] in H.groups[p[-2]]
            K[p[-2]].append((H.groups[p[-2]].index(p[:-1]),j))
        out[l]={}
        for k,g in K.items():
            a,b=zip(*sorted(g))
            assert a==tuple(range(len(H.groups[k])))
            out[l][k]=np.array(b,dtype='i4')
        for p in H.P:
            M=A.S[p+(r-1,)][l]
            for i,j in product(range(len(P)),repeat=2):
                k=P[i][-2]
                if k!=P[j][-2]:assert M[i,j]==0
                else:
                    m=H.groups[k].index(P[i][:-1])
                    n=H.groups[k].index(P[j][:-1])
                    x=frac(M[i,j]);y=frac(H.S[p][k][m,n])
                    assert x*abs(x)*A.w[l][i]/A.w[l][j]==y*abs(y)*H.w[k][m]/H.w[k][n]
    return out

def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    t=perf_counter()
    for d in (2,3):
        for r in (2,3,4,5):
            M=model(d,r)
            prefix(d,r)
            for c in range(1,r//2+1):
                B=crossing(d,r,c)
                print('verified d,r,c',d,r,c,'matrix units',len(B),'cross nnz',np.count_nonzero(B),'sec',round(perf_counter()-t,3),flush=True)
if __name__=='__main__':check()
