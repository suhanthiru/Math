"""Exact instance checks, independent of the generators and LP/tour libraries.
Run even with python -O. Uses standard library only.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations, permutations
from functools import lru_cache
from pathlib import Path
import argparse, json, time, gzip


def require(b,msg='bad data'):
    if not b:raise ValueError(msg)


def number(a):
    require(type(a)==int,'integer required')
    return a


def star_data(n,E,d):
    require(number(d)>0)
    A=[0]*n;w={};seen=set()
    for j,(u,v,a) in enumerate(E):
        require(0<=number(u)<number(v)<n and 0<number(a)<=d and (u,v) not in seen,'support')
        seen.add((u,v))
        A[u]|=1<<j;A[v]|=1<<j
        w[a]=w.get(a,0)|(1<<j)
    return A,w


def rank_mod(rows,m,p=1000003):
    # Full column rank over a prime implies full rank over Q.
    b={}
    for mask in rows:
        r=[mask>>k&1 for k in range(m)]
        for j in range(m):
            if not r[j]:continue
            if j not in b:
                c=pow(r[j],-1,p)
                b[j]=[x*c%p for x in r]
                break
            a=r[j]
            for k in range(j,m):r[k]=(r[k]-a*b[j][k])%p
        if len(b)==m:return True
    return False


def feasible(n,E,d,extreme=False):
    A,w=star_data(n,E,d)
    def load(t):return sum(c*(g&t).bit_count() for c,g in w.items())
    require(all(load(s)==2*d for s in A),'degrees')
    tight=set(A)
    # One side of every cut, updating by symmetric difference of stars.
    t=0
    for i in range(1,1<<(n-1)):
        t ^= A[(i&-i).bit_length()-1]
        z=load(t)
        require(z>=2*d,'cut')
        if z==2*d:tight.add(t)
    if extreme:require(rank_mod(tight,len(E)),'extremality not established')
    return A,tight


def check_metric(C,n):
    require(len(C)==n and all(len(row)==n for row in C))
    for i,r in enumerate(C):
        require(r[i]==0,'diagonal')
        for j,c in enumerate(r):
            require(number(c)>=0 and C[j][i]==c,'distance')
            require(all(c<=r[k]+C[k][j] for k in range(n)),'triangle inequality')


def lpcheck(C,lp):
    n=len(C)
    feasible(n,lp['x'],lp['den'])
    val=Q(sum(C[u][v]*x for u,v,x in lp['x']),lp['den'])
    pi=lp['pi'];beta=lp['cuts'];den=lp['dual_den']
    require(number(den)>0 and len(pi)==n)
    require(all(0<number(t)<(1<<n)-1 and number(w)>0 for t,w in beta))
    require(all(type(a)==int for a in pi))
    for i,j in combinations(range(n),2):
        u=pi[i]+pi[j]+sum(w for t,w in beta if ((t>>i)^(t>>j))&1)
        require(u<=C[i][j]*den,'dual constraint')
    require(den*val==2*(sum(pi)+sum(w for _,w in beta)),'LP duality')
    return val


def tour_bnb(C,bound):
    """An independent proof of a lower bound using enumeration with pruning.
    A path completion contains a tree on all remaining vertices, an edge out
    of the path, and one edge back to the start. Equal states admit dominance.
    """
    n=len(C)
    start=max(range(n),key=lambda i:sum(C[i]))
    nodes=tuple(range(n))
    @lru_cache(None)
    def tree(S):
        if S==0:return (),0,0
        v=tuple(i for i in nodes if S>>i&1)
        A={v[0]};t=0
        while len(A)<len(v):
            c,b=min((C[a][b],b) for a in A for b in v if b not in A)
            A.add(b);t+=c
        return v,t,min(C[start][i] for i in v)
    memo={}
    def visit(i,S,sofar):
        if not S:
            require(sofar+C[i][start]>=bound,'cheaper tour')
            return
        if memo.get((i,S),bound)<=sofar:return
        memo[i,S]=sofar
        v,t,b=tree(S)
        for j in v:
            z=sofar+C[i][j]
            if z+t+b<bound: visit(j,S^(1<<j),z)
    visit(start,((1<<n)-1)^(1<<start),0)
    tree.cache_clear()
    memo.clear()


def walk_bound(r,stars):
    # Independent lower bound by enumerating the kernel via edge column
    # elimination (as opposed to a fundamental-cycle tree). Optional units.
    n=r['n']; E=r['x'];w=r['costs']; d=r['den'];m=len(w)
    kernel=[];cols={}
    for j,(u,v,x) in enumerate(E):
        fs=1<<j; endpoints=(1<<u)|(1<<v)
        while endpoints:
            k=endpoints.bit_length()-1
            if k not in cols:
                cols[k]=(fs,endpoints);break
            a,b=cols[k];fs^=a;endpoints^=b
        if not endpoints:kernel.append(fs)
    require(len(kernel)==m-n+1)
    need=sum(1<<j for j,(_,_,x) in enumerate(E) if x==d and r['force'])
    order=sorted(range(m),key=w.__getitem__)
    for bits in range(1<<len(kernel)):
        f=0
        for i,t in enumerate(kernel):
            if bits>>i&1:f^=t
        cost=0; comp=[1<<v for v in range(n)]
        # Include forced support first. Kruskal then buys doubled links.
        for phase in (0,1):
            for e in order:
                in_f=(f>>e)&1
                if bool((f|need)>>e&1)!=(phase==0):continue
                u,v,_=E[e]
                if phase and comp[u]==comp[v]:continue
                cost+=w[e]*(1 if in_f else 2)
                if comp[u]!=comp[v]:
                    mask=comp[u]|comp[v]
                    for i in range(n):
                        if mask>>i&1:comp[i]=mask
                if phase and comp[0]==(1<<n)-1:break
        require(cost>=r['minimum'],'cheaper support walk')


def check(r,extreme=True,exhaustive=False):
    n=number(r['n']); E=r['x'];d=r['den'];m=len(E)
    stars,tight=feasible(n,E,d,extreme)
    w=r['costs'];T=r['minimum'];rat=Q(r['ratio'])
    require(len(w)==m and all(number(x)>=0 for x in w) and number(T)>0)
    require(type(r['force'])==bool)
    require(rat*sum(a*c for (_,_,a),c in zip(E,w))==d*T,'ratio')
    W=0;counts=[0]*m
    for z,f,b in r['walks']:
        require(number(z)>0 and 0<=number(f)<1<<m and 0<=number(b)<1<<m and not f&b)
        require(all((f&s).bit_count()%2==0 for s in stars),'even')
        touched={0}
        for _ in range(n):
            for j,(u,v,x) in enumerate(E):
                if (f|b)>>j&1 and (u in touched or v in touched):touched.update([u,v])
        require(len(touched)==n,'spanning connected')
        length=0
        for i,(u,v,x) in enumerate(E):
            cnt=((f>>i)&1)+2*((b>>i)&1)
            if r['force'] and x==d:require(cnt>=1,'missing unit edge')
            counts[i]+=z*cnt
            length+=cnt*w[i]
        require(length==T,'nonoptimal support walk')
        W+=z
    require(W>0)
    for i,(u,v,x) in enumerate(E):
        require(counts[i]*d<=rat*W*x,'expected load')
    if r['force']:
        walk_bound(r,stars);return None
    C=r['metric']; tour=r['tour']
    check_metric(C,n)
    require(all(C[u][v]==c for (u,v,_),c in zip(E,w)),'support distance')
    require(sorted(tour)==list(range(n)) and sum(C[v][tour[j-1]] for j,v in enumerate(tour))==T,'tour')
    if n<=15 or exhaustive:tour_bnb(C,T)
    if n>12 or exhaustive:
        # Check that every distance can actually be expanded in the support.
        for start in range(n):
            dist=[None]*n;dist[start]=0
            for j in range(n-1):
                for (u,v,_),cost in zip(E,w):
                    if dist[u]!=None and (dist[v]==None or dist[u]+cost<dist[v]):dist[v]=dist[u]+cost
                    if dist[v]!=None and (dist[u]==None or dist[v]+cost<dist[u]):dist[u]=dist[v]+cost
            require(dist==C[start],'closure')
        walk_bound(r,stars)
    if n<=8 and exhaustive:
        require(min(sum(C[t[i-1]][v] for i,v in enumerate(t)) for a in permutations(range(1,n))
                    for t in [(0,)+a])==T,'full enumeration')
    val=lpcheck(C,r['lp'])
    require(0<val<=Q(T,rat),'LP objective')
    if 'sep_ratio' in r:require(Q(r['sep_ratio'])==T/val,'LP ratio')
    return T/val


def audit_bonn(n):
    t0=time.perf_counter()
    ids=[];best=Q(0); gap=Q(0);stat=Counter();mx=0;opt=0
    with open(f'data/vertices{n}.txt') as data,gzip.open(f'cert/bonn{n}.jsonl.gz','rt') as cert:
        for line in data:
            if not line.strip() or line.startswith('c'):continue
            x=json.loads(cert.readline())
            idx=sum(stat.values())
            require(x['id']==idx and x['n']==n and x['force'] is False)
            costs=[Q(z) for z in line.split()]
            require(len(costs)==n*(n-1)//2)
            require({(i,j):q for (i,j),q in zip(combinations(range(n),2),costs) if q}==
                    {(i,j):Q(q,x['den']) for i,j,q in x['x']},'Bonn row')
            real=check(x,exhaustive=n<=9)
            rate=Q(x['ratio'])
            if rate>best:best=rate;ids=[]
            if rate==best:ids.append(idx)
            opt+=real==rate
            gap=max(gap,real)
            stat[x['den']]+=1
        require(not cert.readline(),'trailing record')
    require(best==gap)
    print('AUDIT',n,sum(stat.values()),'half',stat[1]+stat[2],'best',best,'indices',ids,'LP optimal',opt,'seconds',round(time.perf_counter()-t0,2),flush=True)


def audit_file(name,extreme=True):
    op=gzip.open if str(name).endswith('.gz') else open
    with op(name,'rt') as f:
        best=Q(0);largest=0;count=0
        top={'fixed':Q(0),'mandatory':Q(0),'tour/SEP':Q(0)}
        proven=0
        for line in f:
            r=json.loads(line)
            z=check(r,extreme=extreme)
            key='mandatory' if r['force'] else 'fixed'
            top[key]=max(top[key],Q(r['ratio']))
            if z is not None:
                top['tour/SEP']=max(top['tour/SEP'],z)
                proven+=z==Q(r['ratio'])
            count+=1;best=max(best,Q(r['ratio']));largest=max(largest,r['n'])
    require(count>0)
    print('FILE',name,count,'maximum order',largest,'maxima',{k:str(v) for k,v in top.items() if v},
          'optimum in witness metric',proven,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('orders',nargs='*',type=int)
    p.add_argument('--file',nargs='+')
    p.add_argument('--allow-nonextreme',action='store_true')
    arg=p.parse_args()
    for n in arg.orders:audit_bonn(n)
    for path in arg.file or []:audit_file(path,not arg.allow_nonextreme)
