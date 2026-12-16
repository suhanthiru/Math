"""Verify a finite color strategy, checking every accepted pair without
symmetry reduction. Packed color words in the file are expanded to triples
of parity bits and the rows are explicitly renumbered at child cuts.
"""
from functools import lru_cache
from itertools import combinations,product
from collections import Counter
import gzip,argparse

def need(x,*a):
    if not x:raise ValueError(a)


def validate(q,source=None):
    # A color is a length-three parity pattern. State 3 is the prescribed
    # nonzero total (the third row is even).
    bits=[(0,0,0),(1,0,1),(0,1,1),(1,1,0)]
    def decode(x):
        need(0<=x<4**q)
        v=[]
        for b in range(q):
            v.append(bits[x%4])
            x//=4
        need(sum(any(z) for z in v)<=2)
        return tuple(v)
    def total(cols):
        return tuple(tuple(sum(col[b][r] for col in cols)%2 for r in range(3)) for b in range(q))

    source=source or f'cert/game{q}.txt.gz'
    with gzip.open(source,'rt') as f:lines=[z.split() for z in f]
    sides=[];listed=set()
    for L in lines:
        need(len(L)==q+1 and len(L[-1])==len(lines) and set(L[-1])<=set('01'))
        cols=tuple(sorted(decode(int(x)) for x in L[:-1]))
        need(total(cols)==(bits[3],)*q and cols not in listed)
        sides.append(cols);listed.add(cols)
    allowed=set()
    for i,L in enumerate(lines):
        for j,b in enumerate(L[-1]):
            if b=='1':allowed.add((sides[i],sides[j]))
    start=tuple(sorted(tuple(bits[3] if j==b else bits[0] for b in range(q)) for j in range(q)))
    need((start,start) in allowed)
    for a,b in allowed:need((b,a) in allowed)

    # Direct enumeration per block of ordered labels of a new bundle.
    # The two odd rows may coincide in their label. If distinct, their
    # two labels are each used once in the even row.
    choices=[]
    for i,j in product(range(q),repeat=2):
        choices.append(tuple((int(i==k),int(j==k),int((i==k)!=(j==k))) for k in range(q)))
    candidate=[]
    for blocks in product(choices,repeat=q):
        C=tuple(tuple(v) for v in zip(*blocks))
        demand=[2-sum(any(t) for t in col) for col in C]
        if min(demand)<0:continue
        avail=sum(sum(any(x) for x in B)==1 for B in blocks)
        need(sum(demand)==avail)
        candidate.append(C)
    need(len(candidate)==len(set(candidate)))

    def child(A,B):
        t=total(A)
        need(t==total(B))
        if not all(any(c) for c in t):return False
        # Swap the zero of a total color to the last row.
        def canonical(X):
            C=[]
            for col in X:
                c=[]
                for v,h in zip(col,t):
                    z=h.index(0)
                    pattern=list(v)
                    pattern[z],pattern[2]=pattern[2],pattern[z]
                    c.append(tuple(pattern))
                C.append(tuple(c))
            return tuple(sorted(C))
        return (canonical(A),canonical(B)) in allowed

    @lru_cache(None)
    def possible(old,which,I):
        a=tuple(old[k] for k in range(q) if k not in which)
        b=tuple(old[k] for k in which)
        X=0
        for j,K in enumerate(candidate):
            first=a+tuple(K[k] for k in I)
            second=b+tuple(K[k] for k in range(q) if k not in I)
            if child(first,second):X|=1<<j
        return X
    subsets=[t for i in range(q//2+1) for t in combinations(range(q),i)]
    tests=0
    for a,b in allowed:
        for u,v in product(subsets,repeat=2):
            # The marks in the new bundle can be put in canonical positions
            # by a single permutation once the intersection size is known.
            first=tuple(range(len(u)))
            for k in range(min(len(u),len(v))+1):
                second=tuple(range(k))+tuple(range(q-len(v)+k,q))
                need(len(set(first).intersection(second))==k)
                left=possible(a,u,first)
                right=possible(b,v,second)
                need(left&right,'uncovered',a,b,u,v,k)
                tests+=1
    print('GAME_OK',q,'patterns',len(sides),'accepted',len(allowed),
          'choices',len(candidate),'boundary tests',tests,
          'cached side tests',possible.cache_info().currsize,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('q',type=int,nargs='?',default=3)
    validate(p.parse_args().q)
