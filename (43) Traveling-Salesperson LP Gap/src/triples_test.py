"""Independent walk tests and allocation sweeps for the triple construction."""
import argparse,gzip,io,json,random
from collections import Counter
from itertools import combinations
from math import gcd,lcm
from fractions import Fraction
from pathlib import Path
from triples import allocate,hierarchy,reroot,info,passes,triples,Blocking,require


def run(n,E,q,rng,tries,counts):
    labels=[(u,v) for u,v,w in E for j in range(w)]
    try:
        nodes=hierarchy(n,labels,q)
    except ValueError as exc:
        if str(exc)!='not a binary hierarchy':raise
        counts['not_binary']+=1
        return
    counts['binary']+=1
    def test(P,kind,gen):
        ok=all(passes(info(P,j)[2]) for j in range(len(P)-1))
        try:
            W=triples(n,E,q,P,rng=gen)
        except Blocking:
            require(not ok,'(P) would fail')
            return
        counts[kind+('_P' if ok else '_extension')]+=1
        return W
    W=test(nodes,'first',None)
    if W is not None:return W
    for _ in range(tries):
        new=reroot(nodes,rng.randrange(len(nodes)))
        W=test(new,'later',rng)
        if W is not None:return W
    counts['unresolved']+=1


def sample(n,q,rng,dense):
    # Split a vertex of a triangle repeatedly and repartition its
    # incident unit labels. This preserves feasibility by unit splitting.
    graph=Counter({(0,1):q,(1,2):q,(0,2):q})
    for t in range(3,n):
        v=rng.randrange(t)
        entries=[]
        for e in list(graph):
            if v in e:
                entries.extend([e[0]+e[1]-v]*graph.pop(e))
        require(len(entries)==2*q,'split')
        if dense:rng.shuffle(entries)
        else:
            rng.shuffle(entries)
            entries.sort()
            k=rng.randrange(2*q)
            entries=entries[k:]+entries[:k]
        for j,u in enumerate(entries):
            w=v if j<q else t
            graph[min(w,u),max(w,u)]+=1
        graph[v,t]=q
    return [(u,v,w) for (u,v),w in sorted(graph.items())]


def random_examples(args,rng):
    for q in args.den:
        counts=Counter()
        for r in range(args.random):
            n=[8,17,31,63,107][r%5]
            E=sample(n,q,rng,r%2)
            W=run(n,E,q,rng,args.tries,counts)
            if W and r==0:print('FIRST',q,n,'length',len(W))
        print('TRIPLE_RANDOM',q,dict(counts),flush=True)


def bonn(n,args,rng,out):
    counts={q:Counter() for q in args.den}
    pairs=list(combinations(range(n),2))
    lookup={}
    failures=0
    with open(f'data/vertices{n}.txt',encoding='ascii') as source:
        for idx,s in enumerate(source):
            if s.startswith('c'):continue
            row=s.split()
            if not row:continue
            for t in set(row).difference(lookup):lookup[t]=Fraction(t)
            q=lcm(*(lookup[z].denominator for z in set(row)))
            if q not in counts:continue
            E=[(i,j,int(lookup[z]*q)) for (i,j),z in zip(pairs,row) if lookup[z]]
            cnt=counts[q]
            cnt['all']+=1
            W=run(n,E,q,rng,args.tries,cnt)
            if W and out is not None:
                out.write(json.dumps([n,idx+1,q,E,W],separators=(',',':'))+'\n')
        for q,cnt in counts.items():print('TRIPLE_BONN',n,q,dict(cnt),flush=True)


def sweep(qmax):
    tot=0
    for q in range(1,qmax+1):
        for x in range(q+1):
            for y in range(q+1):
                for d in range(min(x,y)+1):
                    for r in range(x+1):
                        for c in range(y+1):
                            for f in range(max(0,r+c-min(q,x+y-d)),min(r,c)+1):
                                S=[2*q-x-y+d,y-d,x-d,d]
                                L=[(1,1)]*f+[(1,0)]*(r-f)+[(0,1)]*(c-f)+[(0,0)]*(q-r-c+f)
                                A=allocate(L,S)
                                cnt=Counter(z for p in A for z in p)
                                require([cnt[i] for i in range(4)]==S,'supply')
                                tot+=1
    print('CELL_SWEEP_OK',qmax,tot,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--den',type=int,nargs='+',default=[2,3,4,5,6,7,8])
    p.add_argument('--orders',type=int,nargs='+',default=[])
    p.add_argument('--seed',type=int,default=192)
    p.add_argument('--random',type=int,default=0)
    p.add_argument('--tries',type=int,default=5)
    p.add_argument('--sweep',type=int)
    p.add_argument('--output')
    args=p.parse_args()
    rnd=random.Random(args.seed)
    if args.sweep:sweep(args.sweep)
    if args.random:random_examples(args,rnd)
    if args.output:
        with gzip.GzipFile(args.output,'wb',compresslevel=6,mtime=0) as raw:
            with io.TextIOWrapper(raw,encoding='ascii',newline='\n') as out:
                for n in args.orders:bonn(n,args,rnd,out)
    else:
        for n in args.orders:bonn(n,args,rnd,None)
