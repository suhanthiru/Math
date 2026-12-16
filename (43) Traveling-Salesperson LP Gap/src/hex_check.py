"""Check an explicit odd quartic example and its four rooted laws.
All operations are integer, without a dependency on the search program.
"""
from collections import Counter, deque
from pathlib import Path
import gzip,json

DATA=Path("data/hexagon.json")
CERT=Path("cert/hexagon.txt.gz")
def require(test,*msg):
    if not test:raise ValueError(msg)

def simple(n,E):
    require(all(0<=u<v<n for u,v in E) and E==sorted(set(E)))
    P=[[] for i in range(n)];G=[[] for i in range(n)]
    for i,(u,v) in enumerate(E):
        P[u].append(i);P[v].append(i)
        G[u].append(v);G[v].append(u)
    require(all(len(L)==4 for L in P))
    return P,G

def girth(G):
    best=len(G)+1
    for root in range(len(G)):
        dist=[-1]*len(G);dist[root]=0
        parent=[-1]*len(G)
        q=deque([root])
        while q:
            v=q.popleft()
            for u in G[v]:
                if dist[u]==-1:
                    dist[u]=dist[v]+1;parent[u]=v;q.append(u)
                elif parent[v]!=u:
                    best=min(best,dist[v]+dist[u]+1)
        require(-1 not in dist)
    return best

def spectral(G):
    # A (A^2 - 3 I) (A^2 - 9 I) (A^2 - 16 I) = 0, by rows.
    for row in G:
        r=Counter(row)
        for c in (3,9,16):
            a=Counter();b=Counter()
            for i,k in r.items():
                for j in G[i]:a[j]+=k
                b[i]-=c*k
            for i,k in a.items():
                for j in G[i]:b[j]+=k
            r=b
        require(not any(r.values()))

def graph():
    E=[tuple(e) for e in json.loads(DATA.read_text())]
    n=728
    P,G=simple(n,E)
    spectral(G)
    require(girth(G)==12)
    # Check the small-shore exclusion. A cut of size at most 10 after
    # smoothing lifts to size at most 12 before it. For its smaller side
    # use 2 b >= |S| and the girth-12 Moore inequality, with r >= 3 - 12/11.
    a,b,c,d=sorted(G[0])
    F=sorted((u-1,v-1) for u,v in E+[(a,b),(c,d)] if u>0)
    p,g=simple(n-1,F)
    require(girth(g)>=11)
    for s in range(11,25):
        # Average degree at least 4 - 12/s. Even the girth-10 bound
        # rules out this number of vertices.
        r=3*s-12
        require(2*sum(r**i*s**(4-i) for i in range(5))>s**5)
    print('HEX_GRAPH',n,len(E),'spectral identity verified','smoothed',len(p),len(F),flush=True)
    return n-1,F,p

def verify(n,E,P,f,bias,q):
    line=f.readline().split()
    require(line[:2]==['law',str(bias)] and len(line)==3)
    w=int(line[2]);require(w>0)
    mask=[sum(1<<i for i in row) for row in P]
    subs=[{sum(1<<e for a,e in enumerate(row) if k>>a&1):k
           for k in range(16) if k.bit_count()%2==0} for row in P]
    counts=[[0]*16 for i in range(n)]
    doubles=[0]*len(E)
    for r in range(w):
        a,b=f.readline().split()
        F,J=int(a,16),int(b,16)
        require(min(F,J)>=0 and ((F|J)>>len(E))==0 and not (F&J) and not (J&mask[0]))
        for v in range(n):counts[v][subs[v][F&mask[v]]]+=1
        K=J
        while K:
            d=K&-K;K-=d;doubles[d.bit_length()-1]+=1
        # Independent flood after deletion of the parent.
        chosen=(F|J)&~mask[0]
        reached=2;todo=[1]
        while todo:
            u=todo.pop()
            a=mask[u]&chosen
            while a:
                d=a&-a;a-=d
                x,y=E[d.bit_length()-1]
                z=x^y^u
                if not reached>>z&1:reached|=1<<z;todo.append(z)
        require(reached.bit_count()==n-1 and not reached&1,'disconnected',bias,r)
    for v,row in enumerate(counts):
        require(sum(row)==w and all(row[i]==row[i^15] for i in range(16)))
        four=[2*row[i] for i in [3,5,9,0]]
        expected=[2,2,2,0] if bias<0 else [1+2*(j==bias) for j in range(3)]+[1]
        if v:expected=[2-int(j==q[v]) for j in range(3)]+[1]
        require([6*t for t in four]==[w*t for t in expected],'masks',v,four,w,expected)
    require(12*max(doubles)<=w)
    print('HEX_LAW',bias,'rows',w,'doubled',sum(doubles),'peak',max(doubles),'cap',w//12,flush=True)
def main():
    n,E,P=graph()
    with gzip.open(CERT,'rt',encoding='ascii') as f:
        q=list(map(int,f.readline().strip()))
        require(len(q)==n and set(q)<={0,1,2})
        for bias in [-1,0,1,2]:verify(n,E,P,f,bias,q)
        require(not f.read())
    print('HEX_OK')
if __name__=='__main__':main()
