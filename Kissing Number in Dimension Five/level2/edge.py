"""Exact localization on the distinguished inner product and tests of both cuts.
B_j = sum_A w_A b_{t^j}(A). No division by N.
"""
import itertools, math, sys
from fractions import Fraction as Q
from collections import defaultdict
from support import *
from export import gcdscale,lift

ORIGINAL=(0,0,3,4)
SECOND=(0,2,8,7)

def moment(xs,w,d=18):
    q=max(gcdscale(x.flat) for x in xs[1:] if len(x))
    z=gcdscale(w)
    r=1<<q
    buckets=defaultdict(int)
    for k,X,a in zip([3,4],xs[2:],offsets(xs)[2:]):
        edges=list(itertools.combinations(range(k),2))
        byedge=[(i,j,[t for t in range(k) if t not in (i,j)]) for i,j in edges]
        G=[[r]*k for j in range(k)]
        for ix,t in enumerate(X):
            for (i,j),x in zip(edges,t):G[i][j]=G[j][i]=lift(x,q)
            s=lift(w[a+ix],z)*(k-2)
            for i,j,C in byedge:
                buckets[G[i][j]]+=s*(G[i][C[0]]-G[j][C[0]])*(G[i][C[-1]]-G[j][C[-1]])
    m=[0]*(d+1)
    for t,u in buckets.items():
        for j in range(d+1):
            m[j]+=u
            u*=t
    return [Q(v,1<<(z+q*(j+2))) for j,v in enumerate(m)]

def matrices(m,d):
    # Markov--Lukacs. For odd d=2r+1 two localizers with linear factors.
    # For even d=2r use 1 and (1+t)(1-2t).
    if d%2:
        g=((1,1),(1,-2))
    else:g=((1,),(1,-1,-2))
    def mat(f):
        n=(d+1-len(f))//2+1
        return [[sum(x*m[i+j+k] for k,x in enumerate(f)) for j in range(n)] for i in range(n)]
    return list(map(mat,g))
def pivots(A):
    B=[r[:] for r in A]
    ps=[]
    for j in range(len(B)):
        h=B[j][j]
        ps.append(h)
        if h<=0:break
        for i in range(j+1,len(B)):
            t=B[i][j]/h
            for k in range(j+1,len(B)):B[i][k]-=t*B[j][k]
    return ps
def good(m,d):
    return all(not A or pivots(A)[-1]>0 for A in matrices(m,d))
def paircut(m,c=ORIGINAL):
    return sum(u*v*(m[i+j]-2*m[i+j+1]) for i,u in enumerate(c) for j,v in enumerate(c))

def show(label,m,detail=False):
    a,b=paircut(m),paircut(m,SECOND)
    mx=max([-1]+[i for i in range(len(m)) if good(m,i)])
    print(label,'B_old',float(a),'B_new',float(b),'all SPD through degree',mx,flush=True)
    if detail:
        print('exact new',b)
        print('pivots d6/d7',[[[round(float(t),9) for t in pivots(A)] for A in matrices(m,d)] for d in [6,7]])
    return a,b,mx
def read(name):
    if name=='1418':return published()
    if name.startswith('old'):return read_old(int(name[3:]))
    return load(name)
if __name__=='__main__':
    for name in sys.argv[1:] or ['old8','old10','old14','old16','1418']:
        xs,w=read(name)
        m=moment(xs,w,18)
        a,b,mx=show(name,m,True)
        if name in ['old8','old10','old14','old16','1418']:
            if b>=0:raise ArithmeticError('failed to separate')
            if name=='1418' and not Q(-484,1000)<b<Q(-483,1000):raise ArithmeticError('new cut')
            (BASE/'scratch'/f'mom-{name}.json').write_text(json.dumps(list(map(str,m))))
