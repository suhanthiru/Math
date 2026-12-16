"""Independent standard-library check for the exact thin-cut examples.
No import from the law generator. Neither search nor LP software is needed.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations
import gzip, json, sys, time
from pathlib import Path

def need(b,*msg):
    if not b:raise ValueError(msg)

def connected(n,E,selected):
    A=[[] for _ in range(n)]
    for (a,b,c),z in zip(E,selected,strict=True):
        if z:A[a].append(b);A[b].append(a)
    visit={0};P=[0]
    for v in P:
        for j in A[v]:
            if j not in visit:visit.add(j);P.append(j)
    return len(P)==n

def check_x(n,E,d,brute=False):
    need(type(d) is int and d>0 and type(n) is int and n>=3)
    A=[{} for _ in range(n)]
    for a,b,w in E:
        need(all(type(i) is int for i in (a,b,w)) and 0<=a<n and 0<=b<n and a!=b and
             b not in A[a] and 0<w<=d,'edge',a,b,w)
        A[a][b]=A[b][a]=w
    need(all(sum(row.values())==2*d for row in A),'degrees')
    if brute:
        tight=[]
        for mask in range(1,1<<(n-1)):
            cut=sum(w for a,b,w in E if (mask>>a^mask>>b)&1)
            need(cut>=2*d,'cut',mask)
            if cut==2*d:tight.append([i for i in range(n) if (mask>>i)&1])
        return tight
    # Send 2d units from vertex 0 to each vertex, separately. Symmetric
    # residual capacities represent net flow on undirected edges.
    for dst in range(1,n):
        R=[row.copy() for row in A]
        left=2*d
        while left:
            pred=[-1]*n;pred[0]=0;queue=[0]
            for v in queue:
                for w,c in R[v].items():
                    if c and pred[w]<0:pred[w]=v;queue.append(w)
                if pred[dst]>=0:break
            need(pred[dst]>=0,'deficient cut',dst)
            h=left;v=dst
            while v:
                h=min(h,R[pred[v]][v]);v=pred[v]
            need(h>0)
            v=dst
            while v:
                u=pred[v];R[u][v]-=h;R[v][u]+=h;v=u
            left-=h

def rank(n,E,d,active):
    # A full modular minor proves a full rational minor. Unit rows are
    # valid by the degree equations and the cut at their two endpoints.
    P=1000000007
    pivots={}
    def push(row):
        while row:
            h=min(row)
            if h not in pivots:
                f=pow(row[h],-1,P)
                pivots[h]={j:t*f%P for j,t in row.items()}
                break
            f=row[h]
            for j,w in pivots[h].items():
                t=(row.get(j,0)-f*w)%P
                if t:row[j]=t
                elif j in row:del row[j]
    stars=[{} for _ in range(n)]
    for i,(a,b,w) in enumerate(E):
        stars[a][i]=stars[b][i]=1
        if w==d:push({i:1})
    for r in stars:push(r.copy())
    for S0 in active:
        S=set(S0);need(S and len(S)<n and all(0<=v<n for v in S))
        row={i:1 for i,(a,b,w) in enumerate(E) if (a in S)!=(b in S)}
        need(sum(E[j][2] for j in row)==2*d,'inactive cut')
        push(row)
    need(len(pivots)==len(E),'rank',len(pivots),len(E))

def law(n,E,d,terms,scale,e,star=None):
    total=0
    counts=[0]*len(E)
    for w,line in terms:
        need(type(w) is int and w>0 and len(line)==len(E) and set(line)<=set('012'))
        L=list(map(int,line));deg=[0]*n
        need(connected(n,E,L),'connectivity')
        for j,(a,b,z) in enumerate(E):
            t=L[j]
            if z==d:need(t>0,'compulsory edge')
            deg[a]+=t;deg[b]+=t;counts[j]+=t*w
        total+=w
        need(all(t and not t%2 for t in deg),'evenness')
        if star:
            U,I,J=star
            need(L[J]<2 and (not L[J] or L[I]!=1))
    need(total==(3+e)*scale,'mass')
    need(all(x*d<=4*scale*z for x,(_,_,z) in zip(counts,E)),'budget')
    if star:
        U,I,J=star
        need(counts[U]==4*scale and counts[J]*d==4*scale,'anchor load')

def check_seed(k):
    rec=json.loads(Path(f'cert/seed{k}.json').read_text())
    n,d,E=rec['n'],rec['d'],rec['edges']
    need(len(E)==n+k and k==rec['k'])
    u=rec['vertex'];H=rec['star']
    need(set(H)=={i for i,(a,b,z) in enumerate(E) if u in (a,b)})
    need([E[i][2] for i in H]==[d,d-1,1] and 3<=d)
    need(connected(n,E,[z<d for _,_,z in E]),'fractional connectivity')
    # Connect the deleted vertex by just one artificial pendant.
    F=[(a,b,c) for a,b,c in E if c<d and u not in (a,b)]+[(u,(u+1)%n,1)]
    need(connected(n,F,[True]*len(F)),'articulation at the seed anchor')
    active=check_x(n,E,d,True)
    rank(n,E,d,active)
    L=rec['endpoints']
    need([Q(s['eps']) for s in L]==[0,{5:Q(1,9),7:Q(1,12),8:Q(1,16),9:Q(1,24)}[k]])
    for data in L:law(n,E,d,data['rows'],data['scale'],Q(data['eps']),H)
    print('SEED_OK',n,k,d,len(active),[len(y['rows']) for y in L],flush=True)
    return n,d

def check_core(data,seed):
    k,r,n,e,d,E=(data[j] for j in ['k','halvings','n','epsilon','D','edges'])
    e=Q(e)
    a=data['seed']
    N,D=seed[a]
    need(type(r) is int and r>=0 and n==N+4*(r+1) and k==a+3*(r+1)==len(E)-n)
    need(e==Q(1,D*2**r))
    check_x(n,E,d)
    rank(n,E,d,data['tight'])
    need(connected(n,E,[z<d for _,_,z in E]))
    side=set(data['shore'])
    cross=sorted(Q(w,d) for a,b,w in E if (a in side)!=(b in side))
    need(cross==[e,1,1,1],'thin cut')
    law(n,E,d,data['law'],data['scale'],e)
    beta=4/(3+e)
    need(Q(data['beta'])==beta)
    rho=Q(4*k-10,3*k-7)
    if k>=17:need(beta>rho)
    print('THIN_OK',n,k,len(data['law']),'beta',beta,'ladder',rho,'difference',beta-rho,flush=True)

def check_metric(a,core):
    n,h,d,k=a['n'],a['h'],a['D'],a['k']
    m=a['core'];X=a['x'];W=a['optimum_twice'];Z=a['images']
    need(h>=2 and m==core['n'] and d==core['D'] and k==core['k']==len(X)-n)
    need(n==m+3*(h-1) and len(Z)==n)
    S=set(core['shore'])
    need(Z[:m]==[[0 if i in S else h,0] for i in range(m)])
    need(sorted(Z[m:])==[[u,i] for u in range(1,h) for i in range(3)])
    eta=Q(a['eta']);need(eta>0)
    # The quotient has two endpoints and three length-h paths.
    # Check unit subdivisions against the already certified core.
    expected=set()
    for i,j,w in core['edges']:
        if (i in S)==(j in S) or w<d:
            expected.add((min(i,j),max(i,j),w));continue
        if i not in S:i,j=j,i
        path=[i]
        firsts=[b if i==a else a for a,b,t in X if i in (a,b) and t==d]
        need(len(firsts)==1)
        label=Z[firsts[0]][1]
        path.extend(Z.index([z,label]) for z in range(1,h))
        path.append(j)
        for s,t in zip(path,path[1:]):expected.add((min(s,t),max(s,t),d))
    need(expected=={(min(i,j),max(i,j),w) for i,j,w in X})
    check_x(n,X,d)
    check_x(n,W,2)
    def dist(u,v):
        i,a=Z[u];j,b=Z[v]
        if a==b:return abs(i-j)
        return min(i+j,2*h-i-j)
    # Verify every quotient distance, in particular all triangle
    # inequalities, by BFS on the unweighted theta graph.
    graph={t:set() for t in range(m,n)}
    top=next(v for v in range(m) if Z[v][0]==0)
    bot=next(v for v in range(m) if Z[v][0]==h)
    graph[top]=set();graph[bot]=set()
    for i in range(3):
        track=[top]+[Z.index([u,i]) for u in range(1,h)]+[bot]
        for u,v in zip(track,track[1:]):graph[u].add(v);graph[v].add(u)
    for u in graph:
        queue=[u];D={u:0}
        for j in queue:
            for v in graph[j]:
                if v not in D:queue.append(v);D[v]=D[j]+1
        need(len(D)==len(graph) and all(dist(u,v)==z for v,z in D.items()))
    def cost(E,d):return Q(sum(w*dist(a,b) for a,b,w in E),d)+eta*n
    need(cost(X,d)==Q(a['cx'])==(3+Q(core['epsilon']))*h+n*eta)
    need(cost(W,2)==Q(a['lp'])==3*h+n*eta)
    tour=a['tour']
    need(sorted(tour)==list(range(n)))
    need(sum(dist(i,j) for i,j in zip(tour,tour[1:]+tour[:1]))+eta*n==Q(a['C'])==4*h-2+n*eta)
    # On each track any two distinct segments cut off a nonempty
    # interval of internal cities. Missing two segments violates
    # connectivity. An odd track has all h copies at least once.
    # An even track has at least 2(h-1). Endpoint parity gives 0 or 2 odds.
    need(min(6*(h-1),2*h+2*(h-1))==4*h-2)
    R=Q(a['C'])/Q(a['cx']);need(R>Q(4*k-10,3*k-7))
    print('METRIC_OK n',n,'k',k,'x',a['cx'],'lp',a['lp'],'tour',a['C'],
          'ratio_x',R,'ratio_lp',Q(a['C'])/Q(a['lp']),flush=True)

if __name__=='__main__':
    start=time.perf_counter()
    seed={k:check_seed(k) for k in (5,7,8,9)}
    with gzip.open('cert/thin.jsonl.gz','rt') as f:cores=list(map(json.loads,f))
    for a in cores:check_core(a,seed)
    with gzip.open('cert/thin_metric.jsonl.gz','rt') as f:
        metric=json.loads(next(f));need(not f.read(1))
        check_metric(metric,next(x for x in cores if x['k']==17))
    print('HALVING_AUDIT_OK',round(time.perf_counter()-start,2))
