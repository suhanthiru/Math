"""Exact local measures for a binary hierarchy, arbitrary common denominator.
Run with q values to check all eight possible triangle configurations.
"""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as Q
from functools import lru_cache
import sys
from third_round import require,hierarchy


def measure(q,flags):
    # Bundle i faces corner i and i-1. At corner i its mark is 0,
    # at the other end its mark is flags[i] in {0,1}.
    require(q>=2 and len(flags)==3,'input')
    k=q-2
    d=Counter()
    def add(S,wt):
        if not wt:return
        vals=[(s,) if s!=None else range(2,q) for s in S]
        for row in product(*vals):
            d[tuple(frozenset([x]) for x in row)]+=Q(2*wt,k**S.count(None))
    for v in product(range(2),repeat=3):
        num=sum((v[i]==0)!=(v[(i+1)%3]==flags[(i+1)%3]) for i in range(3))
        add(v,[Q(3,2),Q(1),Q(1,2),Q(0)][num])
    for i in range(3):
        j=(i+1)%3
        s=[None]*3;s[i]=0;s[j]=flags[j]
        add(s,k)
        for x in range(2):
            t=[None]*3;t[i]=x
            add(t,k*(2-(x==0)-(x==flags[i])))
    add([None]*3,2*k*(k-1))
    empty=frozenset()
    pairs=[frozenset(pair) for pair in combinations(range(q),2)]
    rem=[Counter({p:2 for p in pairs}) for _ in range(3)]
    if q>2:
        C=(q-1)*(q-2)//2
        val=Q(q*(q-2),3*C*C)
        for i in range(3):
            j=(i+1)%3
            for a,b in product(pairs,repeat=2):
                if 0 in a or flags[j] in b:continue
                keys=[empty]*3;keys[i]=a;keys[j]=b
                d[tuple(keys)]+=val
                rem[i][a]-=val;rem[j][b]-=val
    for i in range(3):
        for p,val in rem[i].items():
            if not val:continue
            keys=[empty]*3;keys[i]=p
            d[tuple(keys)]+=val
    return d


def check(q):
    canonical=None
    sizes=[]
    for flags in product(range(2),repeat=3):
        D=measure(q,flags)
        require(sum(D.values())==3*q*(2*q-1) and min(D.values())>0,'mass')
        require(all(len({len(B)%2 for B in r})==1 for r in D),'parity')
        sizes.append(len(D))
        for i in range(3):
            j=(i+1)%3
            C=Counter()
            for row,w in D.items():
                B=frozenset(q+((1-x) if x<2 and flags[j] else x) for x in row[j])
                C[B|row[i]]+=w
            if canonical is None:canonical=C
            require(C==canonical,'local law')
            for B,w in C.items():
                T=frozenset(q-x if x in {0,q} else x for x in B)
                require(C[T]==w,'swap')
            blank=sum(w for r,w in D.items() if not r[i])
            for a in range(q):
                load=sum(w for r,w in D.items() if a in r[i])+2*blank/q
                require(load==4*(2*q-1),'wrong load')
    print('q',q,'mass',3*q*(2*q-1),'support range',min(sizes),max(sizes),
          '8 configurations OK',flush=True)


def accepts(pieces,q):
    for node in pieces:
        for i,h in enumerate(node.children):
            if h is None:continue
            s=len(set(node.bundles[i])&set(pieces[h].bundles[0]))
            if min(s,q-s)>1:return False
    return True


def scan(n):
    from math import lcm
    from pathlib import Path
    E=list(combinations(range(n),2))
    C=Counter(); B=Counter();A=Counter()
    D={}
    with open(f'data/vertices{n}.txt',encoding='ascii') as f:
        for line in f:
            if line.startswith('c') or not line.strip():continue
            labels=line.split()
            for w in set(labels):
                if w not in D:D[w]=Q(w)
            x=[D[w] for w in labels]
            q=lcm(*(w.denominator for w in x))
            if q<2:continue
            C[q]+=1
            try:
                T=hierarchy(n,[e for w,e in zip(x,E) if w for _ in range(int(q*w))],q)
            except ValueError as ex:
                if str(ex)!='not a binary hierarchy':raise
                continue
            B[q]+=1
            if accepts(T,q):A[q]+=1
    print('order',n,'(denominator,total,binary,one exchange selected hierarchy)')
    for k in sorted(C):print(k,C[k],B[k],A[k])


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('q',type=int,nargs='*')
    p.add_argument('--scan',type=int,nargs='+')
    a=p.parse_args()
    for q in a.q:check(q)
    for n in a.scan or []:scan(n)
