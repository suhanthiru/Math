"""Optimal support-walk covers for triangle instances with arbitrary split arms.
Only Python's standard library. See notes/split-envelope.md.
A bit of 'split' turns on the ladder for the corresponding arm.
A bit of 'twist' exchanges the attachment labels at its right end.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from collections import Counter
from pathlib import Path
import argparse, gzip, json
from audit import require, check, star_data


def make(lengths, split=0, twist=0, full=False):
    h=tuple(lengths)
    require(0<=twist<=7 and 0<=split<=7 and all(type(a)==int and a>=1 for a in h) and len(h)==3)
    I=range(3)
    D=lcm(*h)
    b=[D//a for a in h]
    A=3*D+2*sum(b); T=A+D
    V=[]; S=[]; E=[]; costs=[]; pi=[]; cut=[]; attachments={}
    rail={}; rung={}; tri={}; arm={}
    def link(u,v,weight,t):
        i=len(E)
        E.append((min(u,v),max(u,v),weight))
        costs.append(t)
        return i
    for i in I:
        d=h[i]+1; m=1+(split>>i&1);V.append([])
        whole=0
        for j in range(d):
            pair=list(range(len(pi),len(pi)+m))
            pi.extend([b[i] if m==1 else 0]*m);V[i].append(pair)
            mask=sum(1<<v for v in pair)
            whole|=mask
            if m==2:
                rung[i,j]=link(*pair,2,0)
                cut.append((mask,b[i]))
            if j:
                for a in range(m):
                    rail[i,j-1,a]=link(V[i][j-1][a],pair[a],3-m,b[i])
        cut.append((whole,b[i]))
        for side in (0,1):
            for a in (0,1):
                j=(i+a+1)%3
                t=(a^(side&(twist>>i))) if m==2 else 0
                attachments[i,j,side]=t
                arm[i,j,side]=V[i][side*h[i]][t]
    for i,j in combinations(I,2):
        for e in (0,1):
            tri[i,j,e]=tri[j,i,e]=link(arm[i,j,e],arm[j,i,e],1,b[i]+b[j])
    n=len(pi);stars,_=star_data(n,E,2)
    require(all(sum(t for j,(_,_,t) in enumerate(E) if g>>j&1)==4 for g in stars))
    require(sum(a*c for (_,_,a),c in zip(E,costs))==2*A)
    require(sum(pi)+sum(w for _,w in cut)==A)
    counts=[Q(0)]*len(E); rows=Counter()
    def row(w,x):
        odd=twice=total=0
        adj=[[] for _ in range(n)]
        for j,((u,v,_),t) in enumerate(zip(E,x)):
            require(t in (0,1,2))
            counts[j]+=w*t
            if t==1:odd|=1<<j
            if t==2:twice|=1<<j
            total+=t*costs[j]
            adj[u].extend([v]*t);adj[v].extend([u]*t)
        require(total==T)
        seen={0};q=[0]
        for u in q:
            require(len(adj[u])%2==0)
            for v in adj[u]:
                if v not in seen:seen.add(v);q.append(v)
        require(len(q)==n,'disconnected')
        rows[odd,twice]+=w
    for i in I:
        # arm i is even. A nonnegative gap denotes a broken arm.
        j,k=(i+1)%3,(i+2)%3
        # -1 and -2 specify direct side 0 and 1 in the intact case.
        for g in range(-2,h[i]):
            x=[0]*len(E);boundary={}
            for side in (0,1):
                if g==-side-1:
                    x[tri[j,k,side]]=1
                    for u,v in ((j,k),(k,j)):boundary[u,side]=attachments[u,v,side]
                else:
                    for u in (j,k):
                        x[tri[i,u,side]]=1;boundary[u,side]=attachments[u,i,side]
            for t in range(h[i]):
                if t==g:continue
                for a in range(len(V[i][0])):
                    x[rail[i,t,a]]=3-len(V[i][0])
            if split>>i&1:
                if g>=0:
                    x[rung[i,g]]=x[rung[i,g+1]]=1
                else:
                    x[rung[i,(-1-g)*h[i]]]=1
            options=[]
            for u in (j,k):
                if split>>u&1 and (boundary[u,0]^boundary[u,1])!=((h[u]+1)%2):
                    options.append(range(h[u]+1))
                else:options.append((-1,))
            # Coupling the two uniform choices by the same uniform variate
            # keeps the support linear in the sum of the lengths per scenario.
            br=sorted({Q(z,len(op)) for op in options for z in range(len(op)+1)})
            for lo,hi in zip(br,br[1:]):
                y=x[:]
                for u,op in zip((j,k),options):
                    miss=op[int(lo*len(op))]
                    track=boundary[u,0]
                    if split>>u&1:
                        for t in range(h[u]+1):
                            y[rung[u,t]]=1+(miss==t)
                            if t!=miss:track^=1
                            if t<h[u]:y[rail[u,t,track]]=1
                        require(track==boundary[u,1])
                    else:
                        for t in range(h[u]):y[rail[u,t,0]]=1
                row((hi-lo)*b[i],y)
    require(sum(rows.values())==A)
    for j,((u,v,t),z) in enumerate(zip(E,counts)):
        require(2*z<=T*t and (costs[j]==0 or 2*z==T*t),'load')
    mass=lcm(*(w.denominator for w in rows.values()))
    record=dict(origin=[list(h),split,twist],n=n,x=E,den=2,force=False,costs=costs,minimum=T,
                ratio=str(Q(T,A)),walks=[[int(w*mass),f,c] for (f,c),w in rows.items()])
    if not full:return record
    C=[[0 if u==v else T*10 for v in range(n)] for u in range(n)]
    for (u,v,_),c in zip(E,costs):C[u][v]=C[v][u]=c
    for z in range(n):
        for u in range(n):
            for v in range(n):C[u][v]=min(C[u][v],C[u][z]+C[z][v])
    # Shortcut the first support walk by an Euler circuit.
    f,c=next(iter(rows))
    adj=[[] for _ in range(n)]
    for j,(u,v,_) in enumerate(E):
        for _ in range(((f>>j)&1)+2*((c>>j)&1)):
            adj[u].append(v);adj[v].append(u)
    q=[0];seq=[]
    while q:
        u=q[-1]
        if adj[u]:
            v=adj[u].pop();adj[v].remove(u);q.append(v)
        else:seq.append(q.pop())
    tour=list(dict.fromkeys(seq))
    record.update(metric=C,tour=tour,lp=dict(den=2,x=E,pi=pi,cuts=cut,dual_den=2))
    return record


def cases():
    for h in [(1,1,1),(1,2,3),(2,2,2),(2,3,4),(1,1,6),(3,5,8),(2,11,9),(9,11,14)]:
        for split in range(8):
            for twist in range(8):
                if twist&~split==0:yield h,split,twist
    for L in range(1,7):
        for a,b in [(1,1),(2,3),(3,3),(5,5),(7,8),(11,11),(17,17)]:
            yield (a,b,L),4,0
    yield (33,33,33),7,5


def test(limit):
    ct=Counter();M=0;R=0
    with gzip.open('cert/split_envelopes.jsonl.gz','wt',encoding='ascii') as f:
        for h,split,twist in cases():
            n=sum(h)+3+sum(h[i]+1 for i in range(3) if split>>i&1)
            full=n<=limit
            r=make(h,split,twist,full)
            if full:
                require(check(r)==Q(r['ratio']))
                f.write(json.dumps(r,separators=(',',':'))+'\n')
            ct[full]+=1;M=max(M,n);R+=len(r['walks'])
    print('SPLIT cases',sum(ct.values()),'full through',limit,'full count',ct[True],
          'max n',M,'total rows',R,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=16)
    test(p.parse_args().limit)
