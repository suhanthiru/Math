"""Crosswise reconnection at a black edge. Exact graph and factor tests.

Read the class-I rows through order 14 and two larger examples. For
each black edge try both pairings. Internal and new edges are checked
separately. Parallel occurrences keep their own indices.
"""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import gzip,json
from flows import flow,graph6
from factors import factors

QUERIES=['QsP@P?WC_G?_?W?Q?A??P?@c?D_', 'SsX@?_OA?I?c?_?_?G_@O?C_?P??DG?Ao']

def need(x,*args):
    if not x:raise ValueError(args)

def inspect(n,E):
    cnt=0;white=set();chords=set();parallel={};L=[]
    for M,C,I in factors(n,E):
        white.update(I)
        if any(len(t)%2 for t in C):continue
        cnt+=2**len(C)
        chords.update(I)
        ids={v:i for i,c in enumerate(C)for v in c}
        pair=defaultdict(list)
        for j in M:
            a,b=sorted(ids[v]for v in E[j])
            if a!=b:pair[a,b].append(j)
        for s in pair.values():
            for k in combinations(s,2):parallel[k]=M
        L.append(M)
    need(cnt%3==0,'color count')
    return cnt//3,white,chords,parallel,L

def joint(n,E,pair):
    return flow(n,[e for i,e in enumerate(E)if i not in pair])

def check(g,expected,stat,save=False):
    n,E=graph6(g)
    times,white,chord,parallel,lib=inspect(n,E)
    need(times and sum(1<<j for j in white)==expected,'mask',g)
    black=sorted(set(range(len(E)))-white)
    stat['graphs']+=1
    stat['black edges']+=len(black)
    D={}
    for pair in combinations(black,2):
        i,j=pair
        if set(E[i])&set(E[j]):continue
        y=joint(n,E,pair)
        if y is not None:
            D[pair]=y
            stat['joint pairs']+=1
            if pair in parallel:stat['parallel pairs']+=1
            if not all((i in M)==(j in M)for M in lib):
                stat['possibly different colors']+=1
        else:need(pair not in parallel,'missed joint deletion')
    if save:
        report={'graph6':g,'edges':E,'initial':flow(n,E),'black':black,
                'all_even_matchings':lib,'deletions':[]}
        for (i,j),y in sorted(D.items()):
            r=iter(y)
            x=[0 if k in (i,j) else next(r) for k in range(len(E))]
            diff=next((M for M in lib if (i in M)!=(j in M)),None)
            report['deletions'].append({'pair':[i,j],'values':x,'matching_parallel':parallel.get((i,j)),
                                        'matching_with_only_one':diff})
    for e in black:
        u,v=E[e];S={u,v}
        index={a:j for j,a in enumerate(sorted(set(range(n))-S))}
        internal=[j for j,t in enumerate(E)if not set(t)&S]
        a,b=([i for i,t in enumerate(E) if z in t and i!=e]for z in (u,v))
        need(len(a)==len(b)==2)
        def other(i):
            w,=set(E[i])-S
            return index[w]
        for end in (b,b[::-1]):
            pairs=[tuple(sorted(p))for p in zip(a,end)]
            F=[tuple(index[x]for x in E[j])for j in internal]+[(other(i),other(j))for i,j in pairs]
            need(all(a!=b for a,b in F))
            t,W,C,_,_=inspect(n-2,F)
            need(2*t==times,'count',g,e,t,times)
            stat['reconnections']+=1
            for k,j in enumerate(internal):
                if j in white:continue
                pair=tuple(sorted((e,j)))
                need((k in W)==(pair in D) and (k in C)==(pair in parallel),g,e,j,F)
                stat['internal tests']+=1
            for k,p in enumerate(pairs,len(internal)):
                need((k in W)==(joint(n,E,p) is not None),'new edge',g,e,p)
                if not set(p)&white:
                    need((k in C)==(p in parallel),'new chord',g,e,p)
                    stat['new chord tests']+=1
                stat['new edge tests']+=1
    if save:return report

def main():
    by_order={};overall=Counter()
    for n in range(4,15,2):
        stat=Counter()
        with gzip.open(f'data/tables/cub{n:02d}.g6.tsv.gz','rt') as f:
            for line in f:
                g,b,d,x,m,*_=line.split()
                if x!='-':check(g,int(m,16),stat)
        by_order[n]=stat
        print(n,dict(stat),flush=True)
        overall+=stat
    print('total',dict(overall),flush=True)
    examples=[]
    for g in QUERIES:
        n,E=graph6(g)
        mask=sum(1<<j for j in range(len(E)) if flow(n,E,j) is not None)
        stat=Counter();report=check(g,mask,stat,True)
        print(g,dict(stat),flush=True)
        examples.append(report)
    a,b=examples
    need(a['black']==[7,15,16,22])
    need([x['pair']for x in a['deletions']]==[[7,15],[7,22],[15,16],[16,22]])
    need(any(x['pair']==[7,22]and x['matching_with_only_one'] and not x['matching_parallel']
             for x in a['deletions']))
    need(any(x['pair']==[2,6]and x['matching_with_only_one'] and x['matching_parallel']
             for x in b['deletions']))
    z={'orders':by_order,'examples':examples}
    Path('certificates/reconnect.json').write_bytes((json.dumps(z,indent=1)+'\n').encode('ascii'))
if __name__=='__main__':main()
