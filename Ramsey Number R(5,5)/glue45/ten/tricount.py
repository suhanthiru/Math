"""Discovery only. Balance independent triple and four incidences in the conference branch."""
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,permutations
from functools import lru_cache,reduce
from operator import and_,or_
from pathlib import Path
import sys,os
sys.path.insert(0,'../.solver')
os.environ['OPENBLAS_NUM_THREADS']='1'
import scipy.sparse as sparse
from scipy.optimize import linprog
import numpy as np

def edges(g,s=None):
    s=s if s is not None else range(len(g))
    return [(i,j) for i,j in combinations(s,2) if g[i]>>j&1]
def points(m):
    return tuple(i for i in range(m.bit_length()) if m>>i&1)
def word(g,s):
    return sum(1<<(j*(j-1)//2+i) for j,x in enumerate(s) for i in range(j) if g[x]>>s[i]&1)
@lru_cache(None)
def unpack(n,v):
    g=[0]*n
    for j in range(n):
        for i in range(j):
            if v>>(j*(j-1)//2+i)&1:
                g[j]|=1<<i;g[i]|=1<<j
    return tuple(g)
@lru_cache(None)
def classes(n):
    label={}
    reps=[]
    for i in range(1<<(n*(n-1)//2)):
        if i in label:continue
        g=unpack(n,i)
        for s in permutations(range(n)):label[word(g,s)]=i
        if any(len(edges(g,s))==6 for s in combinations(range(n),4)):continue
        if any(not edges(g,s) for s in combinations(range(n),5)):continue
        reps.append(i)
    return reps,label
def sub(g,m):
    s=points(m)
    return len(s),classes(len(s))[1][word(g,s)]
def tri(g):
    for i,j in edges(g):
        yield g[i]&g[j]
def edge_data(g):
    r=Counter();d=[x.bit_count() for x in g]
    r['E']=1
    for v in d:r['deg',v]+=1
    for i,j in edges(g):
        r['pair',*sorted((d[i],d[j]))]+=1
    for k in (3,4):
        for s in combinations(range(10),k):
            if edges(g,s):continue
            h=reduce(and_,(g[i] for i in s))
            z=h.bit_count()
            r['opp',k,z]+=1
            if k==3:
                u=1023&~(reduce(or_,(g[i] for i in s))|sum(1<<i for i in s))
                for a in points(u):r['mark',z,(g[a]&h).bit_count()]+=1
    return r
def four(t,h):
    r=Counter()
    for i,j in combinations(t,2):r['pair',i,j]-=1
    for i in t:r['t4',i,*h]+=1
    g=unpack(*h)
    for pair in tri(g):r['opp',4,pair.bit_count()]-=1
    return r
def rows(minm,twos=False):
    G=[tuple(map(int,line.split()[1:])) for line in Path('../r35.txt').read_text().splitlines() if line.startswith('10 ')]
    assert len(G)==313
    for i,g in enumerate(G):
        d=[x.bit_count() for x in g]
        if min(d)<(2 if twos else 3) or d.count(2)>2 or sum(d)<2*minm or (sum(d)==30 and d.count(2)):continue
        yield ('C',i,len(edges(g))),edge_data(g)
    dom=(2,3,4) if twos else (3,4)
    for t in combinations_with_replacement(dom,4):
        if sum(t)-max(t)<8:continue
        n=17-sum(t)
        for v in classes(n)[0]:
            yield ('U',t,n,v),four(t,(n,v))
    for p in dom:
        n=9-p
        if n>6:raise ValueError('Only p>=3 supported')
        for v in classes(n)[0]:
            g=unpack(n,v)
            r=Counter()
            r['deg',p]-=3;r['T',p,v]=p
            for pair in tri(g):r['opp',3,pair.bit_count()]-=1
            yield ('T',p,v),r
            used=set()
            for m in range(1,1<<n):
                if not 5-p<=m.bit_count()<=8-p:continue
                r=Counter()
                r['T',p,v]=-1;r['t4',p,*sub(g,m)]-=1
                for i,j in edges(g,points(m)):
                    s=g[i]&g[j]
                    r['mark',s.bit_count(),(m&s).bit_count()]-=1
                key=frozenset(r.items())
                if key in used:continue
                used.add(key)
                yield ('R',p,v,m),r

def test(table):
    ind={};names=[];x=[];y=[];val=[]
    for name,row in table:
        for k,v in row.items():
            if v:
                x.append(ind.setdefault(k,len(ind)))
                y.append(len(names));val.append(v)
        names.append(name)
    A=sparse.csc_matrix((val,(x,y)),shape=(len(ind),len(names)))
    print('constraints and variables',A.shape,flush=True)
    b=np.zeros(len(ind));b[ind['E']]=1
    c=np.array([nm[2] if nm[0]=='C' else 0 for nm in names])
    for obj in [c,-c]:
        ans=linprog(obj,A_eq=A,b_eq=b,options={'threads':1})
        print(ans.message,ans.fun,flush=True)
        if ans.success:
            print([(a,round(v,6)) for a,v in zip(names,ans.x) if a[0]=='C' and v>1e-7],flush=True)
        else:break

if __name__=='__main__':
    test(rows(int(sys.argv[1])))
