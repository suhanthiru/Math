"""Standalone exact verifier for count maps, using only the Python standard library.
It neither imports the solver nor trusts the solver's domain enumeration.
"""
import sys, gzip, json
from math import gcd
from itertools import combinations,product
from pathlib import Path
from collections import Counter

def require(condition, message):
    if not condition:raise ValueError(message)

def unpack(v,k=1):
    n=len(v).bit_length()
    require(len(v)==2**n-1 and all(type(t) is int for t in v) and gcd(*v)==1,'not primitive')
    require(type(k) is int and k>=1,'bad scale')
    subsets=[frozenset(A) for r in range(1,n+1) for A in combinations(range(n),r)]
    return n, [(A,a*k) for A,a in zip(subsets,v) if a>0], [(B,-b*k) for B,b in zip(subsets,v) if b<0]

def geom(v,k,mode):
    """Return legal-point predicate and positive step per axis."""
    n,L,R=unpack(v,k)
    require(mode in ('full','grid','equal','unit','real'),'unknown domain')
    disjoint=[]
    nested=[]
    if mode not in ('full','grid'):
        for i,(X,a) in enumerate(L):
            for j,(Y,b) in enumerate(L):
                if mode=='equal' and a!=b:continue
                if i<j and X.isdisjoint(Y):disjoint.append((i,j))
                if X<Y:nested.append((i,j,b))
    dd=[1 if mode in ('unit','grid') else a for X,a in L]
    def legal(x):
        return (len(x)==len(L) and
                all(type(t) is int and 0<=t<=a and t%d==0 for t,(_,a),d in zip(x,L,dd))
                and not any(x[i] and x[j] for i,j in disjoint)
                and not any(x[i] and x[j]!=b for i,j,b in nested))
    return n,L,R,dd,legal

def distance(x,y):
    return sum(abs(t-u) for t,u in zip(x,y,strict=True))

def verify(cert,allpairs=False,expected=None):
    """Coverage is proved by closure from 0 under every legal positive step."""
    if expected is not None:
        require((cert['vector'],cert['k'],cert['mode'],cert['reduced'])==expected,'unexpected instance')
    n,L,R,dd,legal=geom(cert['vector'],cert['k'],cert['mode'])
    require(n==cert['n'] and type(cert['reduced']) is bool,'header')
    T={}
    for x,z in cert['table']:
        x=tuple(x)
        require(legal(x) and x not in T,'invalid or duplicate input')
        require(len(z)==len(R),'output width')
        require(all(type(t) is int and 0<=t<=b and (not cert['reduced'] or t in (0,b))
                    for t,(_,b) in zip(z,R)),'bad output')
        T[x]=tuple(z)
    for i in range(n+1):
        x=tuple(a*int(i in A) for A,a in L)
        y=tuple(b*int(i in B) for B,b in R)
        require(T.get(x)==y,'incorrect terminal '+str(i))
    edges=0
    for x,z in T.items():
        y=list(x)
        for i,(_,a) in enumerate(L):
            if x[i]==a:continue
            y[i]+=dd[i]
            w=tuple(y)
            if w in T:
                edges+=1
                require(distance(z,T[w])<=dd[i],'edge violation')
            else:require(not legal(w),'incomplete map')
            y[i]-=dd[i]
    if allpairs:
        for u,v in combinations(T,2):
            require(distance(T[u],T[v])<=distance(u,v),'pair violation')
    return dict(points=len(T),edges=edges,pairs=len(T)*(len(T)-1)//2 if allpairs else 0)

def read(path):
    return json.loads(gzip.decompress(Path(path).read_bytes()))

def import_hip(path,v,k):
    n,L,R=unpack(v,k)
    lines=Path(path).read_text().splitlines()
    def letters(A):return ''.join('ABCDEFGHIJKLMN'[i] for i in sorted(A))
    require(lines[4].split()[2:]==[letters(A) for A,_ in L],'LHS term order')
    require(lines[5].split()[2:]==[letters(A) for A,_ in R],'RHS term order')
    T=[]
    for line in lines[7:]:
        w,*values=line.split()
        require(len(w)==len(L) and set(w)<={'0','1'},'term bitstring')
        T.append(([a*int(t) for t,(_,a) in zip(w,L)],list(map(int,values))))
    return dict(n=n,vector=v,k=k,mode='real',reduced=False,table=T)

def one_point(v,x,k=1,reduced=False):
    """Exhaustive independent terminal obstruction, with only nonnegative pruning.
    Returns a feasible value or None. Input x is in mass coordinates.
    """
    n,L,R=unpack(v,k)
    require(len(x)==len(L) and all(t in (0,a) for t,(_,a) in zip(x,L)),'bad x')
    radii=[distance(x,[a*int(i in A) for A,a in L]) for i in range(n+1)]
    def visit(r,budget,z):
        if r==len(R):return z
        B,b=R[r]
        for t in ((0,b) if reduced else range(b+1)):
            new=[d-(b-t if i in B else t) for i,d in enumerate(budget)]
            if min(new)<0:continue
            res=visit(r+1,new,z+[t])
            if res is not None:return res
        return None
    return visit(0,radii,[])

if __name__=='__main__':
    for f in sys.argv[1:]:
        obj=read(f)
        print(f,verify(obj,allpairs=len(obj['table'])<700))
