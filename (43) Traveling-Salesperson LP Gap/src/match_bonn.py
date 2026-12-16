"""Find, store and independently check explicit weighted graph maps to Bonn.

igraph (1.0) is needed only for --make. Matching preserves numerators and
the exact reduced denominator. Indices in both files start at zero.
"""
from pathlib import Path
from math import lcm,ceil
import json,sys,gzip,argparse,time
from collections import Counter
from itertools import combinations
from functools import lru_cache

def check(p,*args):
    if not p: raise ValueError(args)

@lru_cache(None)
def parse(s):
    a,b=s.split(b'/')
    return int(a),int(b)

def bonn(n,ks):
    pairs=list(combinations(range(n),2))
    with open(f'data/vertices{n}.txt','rb') as src:
        i=-1
        for line in src:
            if line.startswith(b'c') or not line.strip():continue
            i+=1
            k=len(pairs)-line.count(b'0/1 ')-(line.rstrip().endswith(b'0/1'))-n
            # Boyd represents zero by 0/1. Use tokens to avoid suffix collisions.
            T=line.split()
            k=len(T)-T.count(b'0/1')-n
            check(len(T)==len(pairs))
            if k not in ks: continue
            deg=[0]*n;A=[]
            for (a,b),h in zip(pairs,T):
                if h==b'0/1':continue
                z,d=parse(h)
                check(z>0)
                A.append((a,b,z,d))
                deg[a]+=1;deg[b]+=1
            if min(deg)<3:continue
            D=lcm(*(q for a,b,z,q in A))
            yield i,k,D,[(a,b,z*(D//q)) for a,b,z,q in A]
        expected={6:2,7:3,8:13,9:56,10:462,11:4973,12:68342,13:1050837,14:17672908}
        check(i+1==expected[n],n,i)

def cores(n,k):
    with open(f'data/supports/{k}_{n}.g6','rb') as G,open(f'data/cores/{k}_{n}.txt','rb') as F:
        h=-1
        for t,line in enumerate(F):
            i,d,*w=map(int,line.split())
            if h!=i:
                check(h<i)
                while h<i:s=next(G).strip();h+=1
                check(s[0]-63==n)
                bits=''.join(format(t-63,'06b') for t in s[1:])
                edges=[(a,b) for a,b in combinations(range(n),2) if bits[b*(b-1)//2+a]=='1']
                edges.sort(key=lambda e:e[::-1])
            check(len(w)==len(edges)==n+k)
            yield t,d,[(a,b,z) for (a,b),z in zip(edges,w)]

def apply_map(E,p):
    return sorted((min(p[a],p[b]),max(p[a],p[b]),w) for a,b,w in E)

def canonical(n,d,E):
    import igraph as ig
    star=[];colors=[0]*n
    for i,(a,b,w) in enumerate(E):
        star.append((a,n+i));star.append((b,n+i))
        colors.append(w)
    order=ig.Graph(n+len(E),star).canonical_permutation(color=colors)
    p=[v for v in order if v<n]
    inv=[None]*n
    for i,j in enumerate(p):inv[j]=i
    return (d,bytes(y for e in apply_map(E,inv) for y in e)),p,inv

def process(n,ks,make):
    t0=time.perf_counter()
    arc=f"cert/sparse/match_{n}_{max(ks)}.gz"
    maps={};raw=Counter()
    for k in ks:
        for t,d,E in cores(n,k):
            raw[k]+=1
            if make:
                key,p,_=canonical(n,d,E)
                maps.setdefault(key,(k,t,p))
            else:maps[k,t]=(d,E)
    if make:
        with open(arc,'wb') as rawf,gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=rawf) as f:
            for i,k,d,E in bonn(n,ks):
                key,_,inv=canonical(n,d,E)
                j,t,p=maps.pop(key)
                check(k==j)
                f.write((' '.join(map(str,[i,k,t,*[p[s] for s in inv]]))+'\n').encode())
        check(not maps,'unmatched core',len(maps))
    else:
        cnt=Counter()
        with gzip.open(arc,'rb') as f:
            for i,k,d,E in bonn(n,ks):
                v,j,t,*p=map(int,next(f).split())
                check(i==v and j==k and sorted(p)==list(range(n)))
                q,F=maps.pop((k,t))
                check(q==d and apply_map(E,p)==sorted(F),i,j,t)
                cnt[k]+=1
            check(not f.read(1))
        for k in ks:
            meta=json.loads(Path(f'cert/sparse/{k}_{n}.json').read_text())
            check(cnt[k]==meta['orbits'] and raw[k]==meta['full'],n,k)
        print('MATCH',n,'orbits',dict(sorted(cnt.items())),'full',dict(sorted(raw.items())),
              'seconds',round(time.perf_counter()-t0,2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,nargs='+')
    p.add_argument('--maxk',type=int,default=8)
    p.add_argument('--make',action='store_true')
    a=p.parse_args()
    for n in a.n:
        ks=range((n+1)//2,min(n-3,a.maxk)+1)
        if a.make:
            process(n,ks,True)
        process(n,ks,False)
