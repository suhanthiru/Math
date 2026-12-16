"""Construct a full unit contraction for any integral normal on <= 5 parties,
or exhibit a graph with (Q-S_P)(G)<0.  Python standard library only.

Run from the project root.  No precomputed cone is needed. Positive answers
use only checked maps, product and feedback cancellation. Negative answers
provide actual cuts, even when the supplied normal is itself invalid.
"""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
import argparse, json, re, sys

sys.path.insert(0,str(Path(__file__).resolve().parent))

from five_proof import (SUBSETS, PAIRS, PERMS, UNIT, dot, normal, coords,
                        perm_indices, relabel)
from rank import subsets, flowcut
from verify import read, verify, require

def orient(m):
    return (m ^ 63,1) if m&32 else (m,0)

def parse(text,n):
    """Terms such as 2AB + AO >= A + B. O is the purifier. 0 is allowed."""
    terms=text.upper().replace(' ','').split('>=')
    require(1<=n<=5 and len(terms)==2,'expected LHS >= RHS on one to five named parties')
    letters='ABCDE'[:n]+'O'
    q=dict.fromkeys(subsets(n),0)
    for side,sgn in zip(terms,(1,-1)):
        if side=='0':continue
        for t in side.split('+'):
            k=re.fullmatch(r'([0-9]*)(['+letters+']+)',t)
            require(k is not None,'bad term '+t)
            s=k.group(2)
            require(len(set(s))==len(s),'repeated letter '+t)
            m=sum(1<<letters.index(a) for a in s)
            if m>>n:m^=(2<<n)-1
            if m:q[m]+=sgn*int(k.group(1) or '1')
    return tuple(q.values())

def expand(q,sgn):
    return [m for m,a in zip(SUBSETS,q,strict=True) for _ in range(sgn*a)]

def padded(q):
    n=len(q).bit_length()
    require(1<=n<=5 and len(q)==(1<<n)-1 and all(type(k)is int for k in q),'integer vector, 1..5 parties')
    d=dict(zip(subsets(n),q))
    return n,tuple(d.get(m,0) for m in SUBSETS)

def parity(q):
    return sum(1<<i for i in range(5) if sum(k for m,k in zip(SUBSETS,q) if m>>i&1)%2)

def bell(i,j):
    return tuple(((m>>i)^(m>>j))&1 for m in SUBSETS)

def basic(i,j):
    a,b,c=(orient(m)[0] for m in (1<<i,1<<j,(1<<i)|(1<<j)))
    return tuple(int(m==a)+int(m==b)-int(m==c) for m in SUBSETS)

def invperm(p):
    return tuple(p.index(i) for i in range(6))

def rename(m,p):
    return orient(sum(1<<p[i] for i in range(6) if m>>i&1))

@lru_cache(None)
def templates():
    P=[(perm_indices(p),invperm(p)) for p in PERMS]
    graphs=json.loads(Path('certificates/five_graphs.json').read_text())
    tests={}
    for j,g in enumerate(graphs):
        if j==0:continue
        u=flowcut(g,5)
        require(all(dot(basic(i,l),u)==0 for i,l in PAIRS),'pairwise additivity')
        for a,p in P:tests.setdefault(relabel(u,a),(j,p))
    require(len(tests)==2252,'graph orbit count')
    return graphs,tests,P

@lru_cache(None)
def generators():
    _,tests,P=templates()
    normals={}
    for j in (0,1,3,4,5,6,7):
        q=table(j)[0]
        for a,p in P:normals.setdefault(relabel(q,a),(j,p))
    require(len(normals)==357,'generator count')
    # Costs on the original cut vectors suffice. No normalization required.
    D=[normal(v) for v in UNIT]
    H=[tuple(dot(row,a) for a in D) for row in tests]
    V=[]
    for q,key in normals.items():
        x=coords(q)
        c=[dot(x,r) for r in H]
        require(min(c)>=0 and x[-1]>0,'cost vector')
        V.append((q,key,x[-1],[(i,a) for i,a in enumerate(c) if a]))
    return sorted(V,key=lambda z:-z[2])

@lru_cache(None)
def table(j):
    c=read('certificates/list_5_unit.json.gz' if j==5 else
           f'certificates/n5_{j}_unit.json.gz')
    q=c['vector']
    verify(c,expected=(q,1,'unit',False))
    return tuple(q),{tuple(x):tuple(y) for x,y in c['table']}

def witness(q,n,g,p):
    """Move old terminal labels by p, and identify added dummy labels with O."""
    def image(i):
        return min(p[i],n) if i<=5 else i-5+n
    edges=[]
    for i,j,w in g['edges']:
        u,v=image(i),image(j)
        if u!=v:edges.append([u,v,w])
    g=dict(vertices=g['vertices']-5+n,edges=edges)
    r=flowcut(g,n)
    a=parity(q)
    x=dot(q,padded(r)[1])
    y=r[subsets(n).index(a)] if a else 0
    require(x<y,'bad negative witness')
    return dict(admits_map=False,graph=g,entropy=r,parity_mask=a,Q=x,S_P=y,gap=x-y)

def decompose(normal_vector):
    n,q=padded(normal_vector)
    a=parity(q)
    rem=list(q)
    pieces=[]
    if a:
        rem[SUBSETS.index(a)]-=1
        pieces.append(('entropy',a,1))
    for i,j in PAIRS:
        t=dot(rem,bell(i,j))
        require(t%2==0,'parity')
        if t<0:
            return witness(q,n,dict(vertices=6,edges=[[i,j,1]]),list(range(6)))
        if t:
            pieces.append(('SA',(i,j),t//2))
            rem=[x-t//2*y for x,y in zip(rem,basic(i,j))]
    if any(rem):
        graphs,tests,_=templates()
        cost=[]
        for r,(j,p) in tests.items():
            t=dot(rem,r)
            if t<0:return witness(q,n,graphs[j],p)
            cost.append(t)
        h=coords(rem)[-1]
        while h:
            for g,(j,p),ht,C in generators():
                if ht>h:continue
                if all(cost[i]>=u for i,u in C):
                    m=min(cost[i]//u for i,u in C)
                    require(1<=m and m*ht<=h,'height')
                    pieces.append((j,p,m))
                    rem=[x-y*m for x,y in zip(rem,g)]
                    for i,u in C:cost[i]-=m*u
                    h-=ht*m
                    break
            else:raise ArithmeticError('integer generation failed')
    require(not any(rem),'inexact decomposition')
    return dict(admits_map=True,parity_mask=a,pieces=pieces)

def folded(x,masks,weights):
    # Full unit product -> count grid -> compatible count grid.
    it=iter(x)
    z=[sum(next(it) for _ in range(a)) for a in weights]
    while True:
        change=False
        for i,A in enumerate(masks):
            if z[i]==0:continue
            for j in range(i+1,len(masks)):
                B=masks[j]
                if not A&B:s,d=z[j],-1
                elif A&B==A:s,d=weights[j]-z[j],1
                else:continue
                if (a:=min(z[i],s)):
                    z[i]-=a;z[j]+=d*a;change=True
        if not change:return tuple(z)

def block(key,p):
    # Input and output masks are in the padded, purifier-oriented convention.
    if key=='entropy':
        return [p],[],lambda x:()
    if key=='SA':
        i,j=p
        L=[1<<i,1<<j];R=[sum(L)]
        f=lambda x:(int(any(x)),)
        p=range(6)
    else:
        q,T=table(key)
        L=expand(q,1);R=expand(q,-1)
        m=[s for s,a in zip(SUBSETS,q) if a>0]
        w=[a for a in q if a>0];v=[-a for a in q if a<0]
        def f(x):
            y=T[folded(x,m,w)]
            return tuple(int(i<c) for b,c in zip(v,y,strict=True) for i in range(b))
    A,C=zip(*(rename(m,p) for m in L));B,D=zip(*(rename(m,p) for m in R))
    def evaluate(x):
        y=f([u^b for u,b in zip(x,C,strict=True)])
        return tuple(z^b for z,b in zip(y,D,strict=True))
    return list(A),list(B),evaluate

class Contraction:
    """Evaluate a product-and-cancellation proof on individual full unit words."""
    def __init__(self,vector,proof=None):
        self.n,q=padded(vector)
        if proof is None:proof=decompose(vector)
        require(proof['admits_map'],'no unscaled map')
        self.left=expand(q,1);self.right=expand(q,-1)
        I=[];O=[];self.ops=[]
        for key,p,times in proof['pieces']:
            require(key in ('entropy','SA',0,1,3,4,5,6,7) and type(times)is int and times>0,'factor')
            if key=='entropy':require(p in SUBSETS,'entropy mask')
            elif key=='SA':require(tuple(p) in PAIRS,'SA pair')
            else:require(sorted(p)==list(range(6)),'permutation')
            A,B,f=block(key,p)
            for _ in range(times):
                self.ops.append((len(I),len(I)+len(A),f))
                I.extend(A);O.extend(B)
        # Match external inputs and outputs first, then pair remaining wires.
        inp=defaultdict(deque);out=defaultdict(deque)
        for i,m in enumerate(I):inp[m].append(i)
        for i,m in enumerate(O):out[m].append(i)
        self.at=[inp[m].popleft() for m in self.left]
        self.take=[out[m].popleft() for m in self.right]
        self.back=[]
        for m in SUBSETS:
            require(len(inp[m])==len(out[m]),'factor sum differs from normal')
            self.back.extend(zip(inp[m],out[m]))
        self.width=len(I)
        for t in range(self.n+1):
            u=5 if t==self.n else t
            require(self(tuple(m>>u&1 for m in self.left))==
                    tuple(m>>u&1 for m in self.right),'wrong pin')
    def __call__(self,x):
        require(len(x)==len(self.left) and all(a in (0,1) for a in x),'expected a unit bit string')
        z=[0]*self.width
        for i,a in zip(self.at,x):z[i]=int(a)
        # Brent cycle detection uses bounded storage. A transient plateau in
        # consecutive state distances alone would not justify stopping.
        def apply():
            return [a for i,j,f in self.ops for a in f(z[i:j])]
        old=z.copy()
        power=1
        for_count=0
        while True:
            vals=apply()
            for i,j in self.back:z[i]=vals[j]
            for_count+=1
            if old==z:break
            if for_count==power:
                old=z.copy()
                power*=2
                for_count=0
        # The last transition was on a cycle, hence its external output is valid.
        return tuple(vals[j] for j in self.take)

def checked_small(f,limit=14):
    d=len(f.left)
    require(d<=limit,'cube too large for exhaustive option')
    T={}
    for x in product(range(2),repeat=d):
        y=f(x)
        require(len(y)==len(f.right) and set(y)<={0,1},'bad output')
        T[x]=y
        for i,a in enumerate(x):
            if a:
                z=T[x[:i]+(0,)+x[i+1:]]
                require(sum(u!=w for u,w in zip(y,z))<=1,'bad edge')
    return len(T)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('inequality')
    parser.add_argument('--word',help='evaluate the proof on this unit input string')
    parser.add_argument('--cube',action='store_true',help='verify all edges, at most 14 input bits')
    k=parser.parse_args()
    q=parse(k.inequality,k.n)
    ans=decompose(q)
    print(json.dumps(dict(vector=q,**ans)))
    if ans['admits_map']:
        f=Contraction(q,ans)
        print('inputs',len(f.left),'outputs',len(f.right),'feedback bits',len(f.back))
        if k.word is not None:print('output',''.join(map(str,f(tuple(map(int,k.word))))))
        if k.cube:print('verified full cube',checked_small(f),'words')
if __name__=='__main__':main()
