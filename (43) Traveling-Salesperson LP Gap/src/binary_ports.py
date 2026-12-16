"""Marked unit and three-unit boundary tests on binary points.
Discovery of applicable catalog points is unnecessary for the proof.
Uses both games, and checks each marked row by fresh graph traversals.
"""
import gzip,json,argparse,time,random,io
from itertools import combinations
from collections import Counter
from third_round import hierarchy
from triples import reroot
from quarter_strategy import Strategy4
from block_strategy import Strategy
from check_triples import need,test

def component(n,E,D,vertex=0,w=None):
    adj=[[] for _ in range(n)]
    for i,(a,b,u) in enumerate(E):
        if i not in D and (w is None or w[i]):
            adj[a].append(b);adj[b].append(a)
    S={vertex};todo=[vertex]
    while todo:
        for x in adj[todo.pop()]:
            if x not in S:
                todo.append(x);S.add(x)
    return S

def three(n,E):
    units=[j for j,(a,b,u) in enumerate(E) if u==4]
    for D in combinations(units,3):
        S=component(n,E,D)
        if len(S)==n:continue
        if all((E[j][0] in S)!=(E[j][1] in S) for j in D):yield D,S

def check(n,E,q,W,D):
    test(n,E,q,W)
    for e in D:need(Counter(w[e] for w in W)=={1:2*q,2:q})
    for w in W:
        if len(D)==3:need(sorted(w[e] for e in D)==[1,1,2])
        for e in D:need(len(component(n,E,{e},w=w))==n,'deletion',e)
    if len(D)==3:
        S=component(n,E,D)
        for w in W:
            need(component(n,E,D,w=w)==S)
            need(len(component(n,E,D,next(i for i in range(n) if i not in S),w))==n-len(S))

def central(n,E,S,game):
    """S is either shore of a three-unit cut, E scaled to 4."""
    edges=[(a,b) for a,b,u in E for _ in range(u)]
    nodes=hierarchy(n,edges,4)
    labels=[int(a in S)+int(b in S) for a,b in edges]
    candidates=[j for j,N in enumerate(nodes)
                if all(sorted(labels[e] for e in b)==[0,0,2,2] for b in N.bundles)]
    need(len(candidates)==1)
    nodes=reroot(nodes,candidates[0])
    junction=nodes.pop()
    blocks=[({},{}) for _ in range(4)]
    for i,B in enumerate(junction.bundles):
        # Bundle i joins corners i and i-1. At row r the chosen path
        # goes through corner r, so bundle i misses row i+1.
        z=7^(1<<((i+1)%3))
        for a in (0,2):
            x,y=[e for e in B if labels[e]==a]
            for j,(bits,_) in enumerate(blocks):bits[(x,y)[j%2]]=z
    for h in junction.children:
        need(h is not None)
        L,R=nodes[h].bundles[:2]
        need(sorted([sorted(labels[e] for e in U) for U in (L,R)])==[[0]*4,[2]*4])
    return game.round(n,E,nodes,blocks)

def run(args):
    games={4:Strategy4(),3:Strategy(3)}
    counts=Counter()
    start=time.perf_counter()
    out=None
    if args.save:
        raw=open('cert/binary_ports.jsonl.gz','wb')
        out=gzip.GzipFile(fileobj=raw,mode='wb',filename='',mtime=0)
    save=Counter()
    with gzip.open('cert/triples_bonn.jsonl.gz','rt') as source:
        for line in source:
            n,k,q,E,_=json.loads(line)
            if q not in (2,3,4) or n>args.top:continue
            q0=q
            if q==2:
                q=4
                E=[(a,b,2*u) for a,b,u in E]
            game=games[q]
            counts[q0,'inputs']+=1
            if args.all:
                labels=[(a,b) for a,b,u in E for _ in range(u)]
                for i,(a,b,u) in enumerate(E):
                    if u!=q:continue
                    W=game.round(n,E,hierarchy(n,labels,q,root=a))
                    check(n,E,q,W,(i,))
                    counts[q0,'marks']+=1
                    if out and save[q0,'mark']<12:
                        out.write((json.dumps([n,k,E,q,[i],W])+'\n').encode('ascii'))
                        save[q0,'mark']+=1
            if q==3:
                T=[(a,b,4 if u==3 else u) for a,b,u in E]
                need(not list(three(n,T)))
            else:
                for D,S in three(n,E):
                    W=central(n,E,S,game)
                    check(n,E,q,W,D)
                    counts[q0,'triples']+=1
                    if out:
                        out.write((json.dumps([n,k,E,q,D,W])+'\n').encode('ascii'))
                        save[q0,'triple']+=1
            if sum(counts[i,'inputs'] for i in (2,3,4))%5000==0:
                print('PORT_TEST',dict(counts),round(time.perf_counter()-start,2),flush=True)
    if out:out.close();raw.close()
    print('BINARY_PORTS_OK',dict(counts),'saved',dict(save),round(time.perf_counter()-start,2),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--all',action='store_true')
    p.add_argument('--save',action='store_true')
    p.add_argument('--top',type=int,default=12)
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    if not a.check:run(a)
    else:
        stats=Counter()
        with gzip.open('cert/binary_ports.jsonl.gz','rt') as source:
            for line in source:
                n,k,E,q,D,W=json.loads(line)
                need(len(D) in (1,3) and all(E[i][2]==q for i in D))
                check(n,E,q,W,D)
                stats[q,len(D)]+=1
        print('PORT_ROWS_OK',dict(stats))
