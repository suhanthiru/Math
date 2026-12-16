"""Separation algorithms for the metric TSP and the symmetric subtour LP.

Use HiGHS only to propose rational numbers. Verification is in audit.py.
Weights in the files are integers divided by the recorded denominator.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import ctypes as ct
import numpy as np
import highspy as hs
from scipy.optimize import linprog
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
from math import gcd, lcm
from functools import reduce,lru_cache

DLL=ct.CDLL(str(Path('.work/kernels.'+('dll' if os.name=='nt' else 'so')).absolute()))
PTR=ct.c_void_p
INT=ct.c_int
for name,args in [('hk',[INT,PTR,PTR]),('mincut',[INT,PTR,PTR]),
                  ('price',[INT,INT,INT,PTR,PTR,PTR,PTR,INT]),('quartic',[INT,INT,PTR,PTR])]:
    f=getattr(DLL,name)
    f.argtypes=args
    f.restype=INT if name=='quartic' else ct.c_int64


def scaled(v):
    d=lcm(*(x.denominator for x in v))
    return [int(x*d) for x in v],d


def approximate(xs):
    # If a proposed reconstruction fails *any* exact test we do not certify it.
    return [Q(float(x)).limit_denominator(10**6) for x in xs]


def rows(n,half=False):
    file=Path('data')/(('half_integral_' if half else '')+f'vertices{n}.txt')
    edges=list(combinations(range(n),2))
    with file.open(encoding='ascii') as f:
        for line in f:
            if not line.strip() or line[0]=='c':continue
            items=line.split()
            if len(items)!=len(edges):raise ValueError(file)
            keep=[(e,Q(s)) for e,s in zip(edges,items) if not s.startswith('0/')]
            w,d=scaled([a for e,a in keep])
            yield d,[(i,j,c) for ((i,j),a),c in zip(keep,w)]


def distances(n,E,c):
    U=max(c)*n+1
    a=[[U]*n for _ in range(n)]
    for i in range(n):a[i][i]=0
    for (i,j,*_),v in zip(E,c):
        a[i][j]=a[j][i]=min(v,a[i][j])
    for k in range(n):
        for i in range(n):
            d=a[i][k]
            for j in range(n):
                if d+a[k][j]<a[i][j]:a[i][j]=d+a[k][j]
    if any(max(r)>=U for r in a):raise ValueError('disconnected')
    return a


def hk(C):
    n=len(C)
    a=np.ascontiguousarray(C,dtype=np.int64)
    if a.shape!=(n,n) or not np.equal(a,C).all():raise ValueError('integer matrix')
    z=np.zeros(n,dtype=np.int32)
    value=DLL.hk(n,a.ctypes.data,z.ctypes.data)
    if value<0:raise ValueError('HK size/overflow')
    tour=z.tolist()
    if sorted(tour)!=list(range(n)) or sum(C[v][tour[i-1]] for i,v in enumerate(tour))!=value:
        raise ArithmeticError('reconstruction')
    return value,tour


def mincut(n,E,w):
    C=np.zeros((n,n),np.int64)
    for (a,b,*_),t in zip(E,w):
        if int(t)!=t or t<0:raise ValueError('nonnegative integer')
        C[a,b]+=t;C[b,a]+=t
    ans=ct.c_uint64()
    z=DLL.mincut(n,C.ctypes.data,ct.byref(ans))
    if z<0:raise ArithmeticError('cut size/overflow')
    return z,ans.value


def cycles(n,E):
    # Tree paths plus each non-tree edge, as binary edge masks.
    adj=[[] for _ in range(n)]
    for i,(a,b,*_) in enumerate(E):
        adj[a].append((b,i));adj[b].append((a,i))
    todo=[0];path={0:0};used=set()
    for a in todo:
        for b,i in adj[a]:
            if b not in path:
                path[b]=path[a]^(1<<i)
                todo.append(b);used.add(i)
    if len(todo)!=n:raise ValueError('disconnected')
    return [path[a]^path[b]^(1<<i) for i,(a,b,*_) in enumerate(E) if i not in used]


class Price:
    def __init__(self,n,E,d,force=False):
        self.n=n
        self.E=E
        self.forced=int(force)
        self.edges=np.array([[a,b,x==d] for a,b,x in E],dtype=np.int32)
        self.basis=np.array(cycles(n,E),dtype=np.uint64)
        self.out=np.zeros(2,dtype=np.uint64)
    def __call__(self,c):
        if len(c)!=len(self.E):raise ValueError('dimension')
        w=np.ascontiguousarray(c,dtype=np.int64)
        if not np.equal(w,c).all():raise ValueError('integer prices')
        z=DLL.price(self.n,len(self.E),len(self.basis),self.edges.ctypes.data,
                    w.ctypes.data,self.basis.ctypes.data,self.out.ctypes.data,self.forced)
        if z<0:raise ArithmeticError('pricing size/overflow')
        f,b=self.out.tolist()
        row=[((f>>i)&1)+2*((b>>i)&1) for i in range(len(c))]
        if sum(a*j for a,j in zip(c,row))!=z:raise ArithmeticError('wrong price')
        return z,row


def sparse(w):
    return [[i,a] for i,a in enumerate(w) if a]


def subtour(C):
    """Solve degree plus cut constraints x>=0, initially just all pairs.
    Pair cuts imply x<=1. Both proposed primal and dual must be certified.
    """
    n=len(C)
    E=list(combinations(range(n),2));m=len(E)
    def cut(S):
        return [((S>>i)^(S>>j))&1 for i,j in E]
    degree=[cut(1<<i) for i in range(n)]
    costs=[C[i][j] for i,j in E]
    cuts=[(1<<i)+(1<<j) for i,j in E]
    con=[cut(S) for S in cuts]
    while True:
        sol=linprog(costs,A_eq=degree,b_eq=[2]*n,A_ub=-np.asarray(con),b_ub=[-2]*len(cuts),
                    method='highs-ds')
        if not sol.success:raise ArithmeticError(sol.message)
        w,d=scaled(approximate(sol.x))
        value,S=mincut(n,E,w)
        if value>=2*d:break
        if S in cuts:raise ArithmeticError('separation reconstruction')
        cuts.append(S);con.append(cut(S))
    dual,k=scaled(approximate(list(sol.eqlin.marginals)+list(-sol.ineqlin.marginals)))
    if sum(x*v for x,v in zip(w,costs))*k!=2*d*sum(dual):raise ArithmeticError('LP objectives')
    return dict(den=d,x=[[a,b,y] for (a,b),y in zip(E,w) if y],dual_den=k,
                pi=dual[:n],cuts=[[S,v] for S,v in zip(cuts,dual[n:]) if v])


def worst(n,E,d,force=False,warm=None):
    """Find the exact fixed-vector gap or its variant requiring unit edges.
    Each returned solution has primal and dual evidence, no floating residual.
    """
    m=len(E); x=[a for i,j,a in E]
    oracle=Price(n,E,d,force)
    cols=list(warm or [])
    if not cols:cols.append(oracle([1]*m)[1])
    # Reverse the normalization of the max-ratio LP. Every walk costs >=1.
    model=hs.Highs()
    model.setOptionValue('output_flag',False)
    model.setOptionValue('threads',1)
    model.setOptionValue('solver','simplex')
    model.setOptionValue('primal_feasibility_tolerance',1e-9)
    model.setOptionValue('dual_feasibility_tolerance',1e-9)
    model.addCols(m,x,np.zeros(m),np.full(m,hs.kHighsInf),0,[],[],[])
    last=0
    for iteration in range(2500):
        while last<len(cols):
            row=cols[last]
            indices=[i for i,v in enumerate(row) if v]
            model.addRow(1.,hs.kHighsInf,len(indices),indices,[row[i] for i in indices])
            last+=1
        model.run()
        if model.getModelStatus()!=hs.HighsModelStatus.kOptimal:
            raise ArithmeticError(model.getModelStatus())
        ans=model.getSolution()
        # Intermediate separation can use rounded prices. Before terminating
        # we price again at the actual rational metric and check the dual.
        c=[max(0,round(v*10**9)) for v in ans.col_value]
        val,y=oracle(c)
        if val<10**9-3*m and y not in cols:
            cols.append(y)
            continue
        c,den=scaled(approximate(ans.col_value))
        val,y=oracle(c)
        if val<den:
            if y in cols:raise ArithmeticError('failed metric reconstruction')
            cols.append(y)
            continue
        if val!=den:raise ArithmeticError('wrong scale')
        w,k=scaled(approximate(ans.row_dual))
        if sum(a*b for a,b in zip(x,c))*k!=sum(w)*den:raise ArithmeticError('gap objectives')
        ratio=Q(d*k,sum(w))
        mix=[]
        for z,row in zip(w,cols):
            if not z:continue
            f=sum(1<<e for e,y in enumerate(row) if y==1)
            b=sum(1<<e for e,y in enumerate(row) if y==2)
            mix.append([z,f,b])
        return dict(costs=c,minimum=val,ratio=str(ratio),walks=mix,
                    force=bool(force),steps=iteration+1)
    raise RuntimeError('nontermination')


def instance(n,E,d,force=False):
    if mincut(n,E,[w for i,j,w in E])[0]!=2*d:raise ValueError('cut')
    r=worst(n,E,d,force)
    r.update(n=n,den=d,x=E)
    if not force:
        C=distances(n,E,r['costs'])
        opt,tour=hk(C)
        if opt!=r['minimum']:raise ArithmeticError('TSP gap')
        r.update(metric=C,tour=tour,lp=subtour(C))
    return r
