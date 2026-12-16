"""Reproduce the q=4 checks on hierarchies and denominator-four Bonn rows."""
import argparse,json,random,time
from collections import Counter
from itertools import combinations
from third_round import Piece,require
from quarter import quarters,certificates


def sample(n,rng,mode):
    """Build a random valid binary tree by repeated vertex splits.
    Each new pair has four labels between them. Preserve the exact history.
    """
    E=[];P=[];leaves=[None]*n
    def newbundle(u,v):
        t=tuple(range(len(E),len(E)+4))
        E.extend([[u,v] for i in range(4)])
        return t
    def add(u,v,left,right):
        k=len(P);K=newbundle(u,v)
        P.append([left,right,K,[None]*3,False])
        leaves[u]=(k,2);leaves[v]=(k,1)
    add(1,2,newbundle(0,1),newbundle(0,2))
    for v in range(3,n):
        u=rng.randrange(1,v)
        i,j=leaves[u];A,B=(list(P[i][l%3]) for l in (j,j+1))
        rng.shuffle(A);rng.shuffle(B)
        t=2 if mode=='balanced' else rng.choice([0,2] if P[i][4] else [0,1,2])
        if t==1:P[i][4]=True
        left=tuple(A[t:]+B[:t]);right=tuple(B[t:]+A[:t])
        for e in right:E[e][E[e].index(u)]=v
        P[i][3][j]=len(P)
        add(u,v,left,right)
        if t==1:P[-1][4]=True
    graph=Counter(tuple(sorted(e)) for e in E)
    labels={};pos=0
    data=[]
    for (u,v),w in graph.items():
        data.append((u,v,w))
        labels[u,v]=list(range(pos,pos+w));pos+=w
    idx=[labels[tuple(sorted(e))].pop() for e in E]
    def bundle(B):return tuple(idx[a] for a in B)
    nodes=[Piece(tuple(map(bundle,(a,b,c))),tuple(None if h is None else n-3-h for h in children)) for a,b,c,children,_ in reversed(P)]
    return data,nodes

def examples(cert):
    rng=random.Random(450017)
    with open('cert/quarter_examples.jsonl','w',encoding='ascii') as out:
        for n in (3,4,8,16,25,51,113,257):
            for mode in ('balanced','mixed'):
                for repeat in range(4):
                    E,T=sample(n,rng,mode)
                    W=quarters(n,E,cert=cert,nodes=T)
                    if n<=51 and repeat==0:
                        item=dict(n=n,mode=mode,x=E,den=4,pieces=[[p.bundles,p.children] for p in T],walks=W)
                        out.write(json.dumps(item,separators=(',',':'))+'\n')
            print('QUARTER samples',n,8,'verified')

def bonn(n,cert):
    labels={'0/1':0,'1/4':1,'1/2':2,'3/4':3,'1/1':4}
    counts=Counter();start=time.perf_counter()
    pairs=list(combinations(range(n),2))
    with open(f'data/vertices{n}.txt',encoding='ascii') as f:
        for line in f:
            if line[0]=='c' or '/4' not in line:continue
            row=line.split()
            if any(t not in labels for t in row):continue
            require(len(row)==len(pairs),'line length')
            E=[(u,v,labels[w]) for (u,v),w in zip(pairs,row) if labels[w]]
            try:
                quarters(n,E,cert=cert)
                counts['verified']+=1
            except ValueError as e:
                if str(e) not in ('adjacent single swaps','not a binary hierarchy'):raise
                counts[str(e)]+=1
    print('QUARTER Bonn',n,'denom=4',sum(counts.values()),dict(counts),'seconds',round(time.perf_counter()-start,2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--examples',action='store_true')
    p.add_argument('orders',type=int,nargs='*')
    args=p.parse_args()
    cert=certificates()
    if args.examples:examples(cert)
    for n in args.orders:bonn(n,cert)
