"""Independent verification of the saved q-block walk examples.

No sampling or rerooting is needed. The optional strategy replay
also reconstructs walks by the q=3 or q=4 conditional strategy.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import gzip,json,random


def need(ok,*a):
    if not ok:raise ValueError(a)


def test(n,E,q,W):
    need(isinstance(q,int) and q>0 and len(W)==3*q)
    endpoints=set()
    degrees=[0]*n
    for a,b,c in E:
        need(0<=a<b<n and type(c)is int and 1<=c<=q)
        need((a,b) not in endpoints)
        endpoints.add((a,b))
        degrees[a]+=c;degrees[b]+=c
    need(set(degrees)=={2*q})
    total=[0]*len(E)
    for w in W:
        need(len(w)==len(E))
        adj=[set() for _ in range(n)];deg=[0]*n
        for i,(u,v,p) in enumerate(E):
            k=w[i]
            need(type(k)is int and k>=0 and (p<q or k>0))
            if k:
                adj[u].add(v);adj[v].add(u)
                deg[u]+=k;deg[v]+=k
                total[i]+=k
        need(all(z>0 and not z%2 for z in deg))
        reached={0};stack=[0]
        while stack:
            for v in adj[stack.pop()]:
                if v not in reached:
                    stack.append(v);reached.add(v)
        need(len(reached)==n)
    need(total==[4*p for a,b,p in E])


def check_bonn(path,T=None):
    counts=Counter();cases=set()
    file=None;order=None
    tested=0
    with gzip.open(path,'rt') as f:
        for z in f:
            n,idx,q,E,W=json.loads(z)
            need((n,idx) not in cases);cases.add((n,idx))
            if order!=n:
                need(order is None or order<n)
                order=n
                if file:file.close()
                file=open(f'data/vertices{n}.txt',encoding='ascii')
                line=0
            need(line<idx)
            while line<idx:
                s=next(file)
                line+=1
            fields=s.split()
            need(len(fields)==n*(n-1)//2)
            original={(a,b):Fraction(t) for (a,b),t in zip(combinations(range(n),2),fields) if t!='0/1'}
            original={k:v for k,v in original.items() if v}
            need(original=={(a,b):Fraction(c,q) for a,b,c in E})
            test(n,E,q,W)
            counts[n,q]+=1
            if T and q==T.q:
                test(n,E,q,T.round(n,E))
                tested+=1
    if file:file.close()
    for n in sorted(set(n for n,q in counts)):
        print('LABEL_WALKS',n,{q:k for (m,q),k in counts.items() if m==n},flush=True)
    print('BLOCK_ARCHIVE_OK','inputs',sum(counts.values()),'walks',sum(3*q*c for (n,q),c in counts.items()),'strategy',tested,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--strategy',type=int)
    p.add_argument('--random',type=int,default=0)
    p.add_argument('--file',default='cert/triples_bonn.jsonl.gz')
    a=p.parse_args()
    T=None
    if a.strategy:
        from block_strategy import Strategy
        from triples_test import sample
        if a.strategy==4:
            from quarter_strategy import Strategy4
            T=Strategy4()
        else:T=Strategy(a.strategy)
        rng=random.Random(2183)
        for r in range(a.random):
            n=[12,13,29,45,101][r%5]
            E=sample(n,a.strategy,rng,r%2)
            test(n,E,a.strategy,T.round(n,E))
        print('STRATEGY_SAMPLES_OK',a.strategy,a.random,flush=True)
    check_bonn(a.file,T)
