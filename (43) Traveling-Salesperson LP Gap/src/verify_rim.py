"""Separate checker of the exact two rim instances. No imports from generators.
The large walk law is checked by marginalization, without listing its product space.
"""
import collections, hashlib, heapq, json, math
from pathlib import Path
from fractions import Fraction as F

def check(b,*args):
    if not b:raise ValueError(args)
def key(u,v):
    return (u,v) if u<v else (v,u)
def load(name):
    res=[]
    for folder in ('data','cert'):
        f=Path(folder,'rim',name+'.json')
        src=f.read_bytes()
        print(f,hashlib.sha256(src).hexdigest())
        res.append(json.loads(src))
    return res

def graph(n,rows,zero=False):
    out={}
    for u,v,a in rows:
        check(all(type(x)==int for x in (u,v,a)))
        check(0<=u<v<n and (u,v) not in out and a>=int(not zero))
        out[u,v]=a
    return out

def deg(n,x):
    a=[0]*n
    for (u,v),k in x.items():
        a[u]+=k;a[v]+=k
    return a

def conn(n,x):
    adj=[[] for _ in range(n)]
    for u,v in x:adj[u].append(v);adj[v].append(u)
    todo=[0];seen={0}
    for v in todo:
        for u in adj[v]:
            if u not in seen:todo.append(u);seen.add(u)
    check(len(seen)==n)

def complete(n,c):
    adj=[{} for _ in range(n)]
    for (u,v),w in c.items():adj[u][v]=adj[v][u]=w
    dist=[]
    for root in range(n):
        # Upper by explicit relaxation from the source, lower by feasible
        # distance labels. Edge inequalities imply all triangle inequalities.
        d=[math.inf]*n;d[root]=0;todo=[(0,root)]
        while todo:
            v,a=heapq.heappop(todo)
            if d[a]!=v:continue
            for b,w in adj[a].items():
                if d[b]>v+w:
                    d[b]=v+w
                    heapq.heappush(todo,(v+w,b))
        check(max(d)<math.inf and d[root]==0 and min(d)>=0)
        check(all(abs(d[u]-d[v])<=w for (u,v),w in c.items()))
        check(all(d[i]==dist[i][root] for i in range(root)))
        dist.append(d)
    return dist

def check_cuts(n,E,r):
    check(set(deg(n,E))=={2*r})
    adj=[{} for _ in range(n)]
    for (u,v),w in E.items():
        check(1<=w<=r)
        adj[u][v]=adj[v][u]=w
    for dst in range(1,n):
        residual=[z.copy() for z in adj]
        for iteration in range(2*r):
            todo=[0];prev={0:-1}
            for v in todo:
                for u,w in residual[v].items():
                    if w>0 and u not in prev:prev[u]=v;todo.append(u)
                if dst in prev:break
            check(dst in prev,'cut',todo)
            u=dst
            while u:
                v=prev[u]
                residual[v][u]-=1;residual[u][v]+=1
                u=v

def tour(n,order,dist):
    check(sorted(order)==list(range(n)))
    return sum(dist(v,order[i-1]) for i,v in enumerate(order))

def cap9():
    X,P=load('cap-9')
    n,h,d,K=(X[k] for k in ('n','h','den','scale'))
    r=n-1
    check(h==9 and d==2*h and K==8*n and X['unit_offset']==1)
    x=graph(n,X['x']);c=graph(n,X['cost_graph'],True)
    check(set(c)==set(x));check_cuts(n,x,d)
    a=complete(n,c)
    check(all(w==a[i][j] for (i,j),w in c.items()))
    metric=lambda i,j:K*a[i][j]+int(i!=j)
    # The combination of tours is a second all-cuts witness.
    Z=[key(i,(i+1)%r) for i in range(r)];rim=set(Z)
    spoke=set(x)-rim
    D=[e for e in Z if x[e]!=d]
    check(len(D)==d and all(x[e]==d-1 for e in D))
    counter=collections.Counter()
    for e in D:
        walk=(rim-{e})|{(u,r) for u in e}
        check(walk<=set(x) and set(deg(n,dict.fromkeys(walk,1)))=={2})
        conn(n,walk);counter.update(walk)
    check(counter==x)
    # Explicit positive dual. Each listed cut receives K times the price
    # in the JSON, in addition to 1/2 for every singleton.
    dual=[(set(q),v) for q,v in P['dual']]
    check(all(q and q<set(range(n)) and type(v)==int and v>=0 for q,v in dual))
    for i in range(n):
        for j in range(i):
            check(sum(v for q,v in dual if (i in q)!=(j in q))<=a[i][j])
    exact=2*K*sum(v for q,v in dual)+n
    check(sum(metric(i,j)*w for (i,j),w in x.items())==d*exact)
    check(exact==P['LP']==P['TSP']==tour(n,P['tour'],metric))
    # Every off-rim metric edge between rim vertices can expand to the
    # cycle at no greater base price, without inserting any hub visit.
    rc=complete(r,{e:c[e] for e in Z})
    check(all(row==a[i][:r] for i,row in enumerate(rc)))
    total=sum(v for v,*rest in P['rows'])
    mu=collections.Counter();real=0;pay=0
    all_price=sum(c[e] for e in Z)
    # Bound the full walk price, even allowing a disconnected interior.
    for freq,i,j,k in P['rows']:
        check(freq>0 and i!=j and (i,r) in spoke and (j,r) in spoke and k in (1,2))
        for u in (i,j):mu[u,r]+=freq*k
        if k==1:
            # Only two singly used spokes. The rim interior must be connected.
            real+=freq
            left,right=sorted((i,j))
            arcs=(Z[left:right],Z[:left]+Z[right:])
            least=min(all_price+sum(c[e] for e in arc)-2*max(c[e] for e in arc)
                      for arc in arcs)
        else:
            # All even on the rim, or all odd. At most two components of
            # the former can attach to the hub. Delete the two costliest.
            least=min(all_price,2*(all_price-sum(sorted((c[e] for e in Z),reverse=True)[:2])))
        pay+=freq*(least+k*(c[i,r]+c[j,r]))
    check(3*real==2*total and set(mu)==spoke)
    check(all(3*d*w==4*total*x[e] for e,w in mu.items()))
    strict=K*F(pay,total)-F(4,3)*exact
    check(strict>0 and strict==F(P['conditional_gt_4LP_over_3']))
    print('CAP_OK',n,'metric LP = TSP =',exact,'conditional lower excess >=',strict)

def lifted():
    X,P=load('lift-64-16')
    N=X['n'];r=X['groupsize'];d=X['den'];q=P['den'];K=X['scale']
    n=N//r;paths=X['paths'];h=len(paths[0])-1
    check(r==2*d and d==16 and h==64 and q==2 and K==8*N and X['unit_offset']==1)
    check(len(paths)==3 and all(len(v)==h+1 for v in paths))
    check(n*r==N and sorted(sum(paths,[]))==list(range(n)))
    y=graph(n,P['y']);check_cuts(n,y,q)
    expected={}
    for path in paths:
        for i,j in zip(path,path[1:]):expected[key(i,j)]=q
    for z in (0,h):
        for i in range(3):expected[key(paths[i][z],paths[i-1][z])]=1
    check(expected==y)
    x=graph(N,X['x'])
    check(set(deg(N,x))=={2*d})
    # Verify the hypotheses of the cut proof. A proper split of one
    # group crosses at least two cycle edges of weight >=1/2. Splitting
    # two groups suffices. If only one is split and so is its complement,
    # the latter contributes >=1 by the tested quotient cuts. For a
    # subset within one cycle use its induced forest and degree equations.
    inside=set();ext=collections.defaultdict(list)
    for z in range(n):
        for a in range(r):
            e=key(z*r+a,z*r+(a+1)%r)
            check(x[e]==d-int(a%2==0))
            inside.add(e)
    for (i,j),w in x.items():
        if (i,j) in inside:continue
        u,v=i//r,j//r
        check(u<v and w==1)
        ext[u,v].append((i,j))
    check(set(ext)==set(y))
    check(all(q*len(ext[e])==d*w for e,w in y.items()))
    # All nonunits are one even cycle. Alternation leaves just one
    # perturbation. Every tight group cut uses only light edges.
    fractional={e:1 for e,w in x.items() if w<d}
    check(set(deg(N,fractional))=={2});conn(N,fractional)
    for k in (1,d-1,d):check(set(deg(N,{e:1 for e,w in x.items() if w==k}))=={1})
    # Marginalize the independent exterior choices, using the fact that
    # each active group sees exactly two odd projected edges.
    check(P['choices']=='one_label_uniform_per_used_edge')
    rows=P['rows'];m=len(rows);load=collections.Counter()
    boundary=[collections.Counter() for _ in range(n)]
    for row in rows:
        f=graph(n,row);check(set(f)<=set(y))
        check(all(a%2==0 for a in deg(n,f)))
        conn(n,f);load.update(f)
        labels=[[] for _ in range(n)]
        for e,count in f.items():
            if count%2==0:continue
            u,v=e
            labels[u].append([a%r for a,b in ext[e]])
            labels[v].append([b%r for a,b in ext[e]])
        for i,L in enumerate(labels):
            if not L:
                boundary[i][()]+=F(1,m)
                continue
            check(len(L)==2)
            mass=F(1,m*len(L[0])*len(L[1]))
            for a in L[0]:
                for b in L[1]:boundary[i][tuple(sorted((a,b)))]+=mass
    check(all(3*d*load[e]==4*m*len(ext[e]) for e in y))
    check(all(t==boundary[0] for t in boundary))
    mu=boundary[0]
    check(sum(mu.values())==1 and mu[()]==F(1,3))
    check(all(sum(p for S,p in mu.items() if i in S)==F(2,3*d) for i in range(r)))
    # Reconstruct multiplicities and check each local state, including
    # parity at every vertex and compulsory units.
    loads=[F(0) for _ in range(r)];seen=set()
    for S,A,B in P['rim']:
        S=tuple(sorted(S));check(S in mu and S not in seen);seen.add(S)
        check(A>=0 and B>=0 and A&B==0 and (A|B)<(1<<r))
        cnt=[(A>>j&1)+2*(B>>j&1) for j in range(r)]
        check(cnt.count(0)<=1 and all(cnt[j]>0 for j in range(1,r,2)))
        check(tuple(j for j in range(r) if (cnt[j-1]+cnt[j])%2)==S)
        for j,w in enumerate(cnt):loads[j]+=mu[S]*w
    check(seen==set(mu))
    check(all(3*d*z<=4*(d-int(j%2==0)) for j,z in enumerate(loads)))
    # Metric and dual. The interval family has h(h-1)/2 cuts of price
    # K/(h-1) on each arm. Count separating intervals by bit sets.
    blocks=[{v} for v in range(n)]
    for t in [0,-1]:
        group={p[t] for p in paths}
        for v in group:blocks[v]=group
    ix={b:i for i,b in enumerate(sorted({min(z) for z in blocks}))}
    col=[ix[min(z)] for z in blocks]
    g={key(col[u],col[v]):1 for u,v in y if col[u]!=col[v]}
    dist=complete(len(ix),g)
    bits=[0]*n;k=0
    for path in paths:
        for i in range(1,h):
            for j in range(i,h):
                k+=1
                for v in path[i:j+1]:bits[v]|=1<<k
    for i in range(n):
        for j in range(i):
            check((bits[i]^bits[j]).bit_count()<=(h-1)*dist[col[i]][col[j]])
    metric=lambda i,j:K*dist[col[i//r]][col[j//r]]+int(i!=j)
    primal=F(sum(w*metric(i,j) for (i,j),w in x.items()),d)
    check(primal==P['LP']==2*F(k*K,h-1)+N)
    # A closed walk in this base graph covering every city has common
    # parity per arm, at most one hole per arm and evenly many odd arms.
    bound=min(sum(h if i>>j&1 else 2*(h-1) for j in range(3))
              for i in range(8) if i.bit_count()%2==0)
    check(tour(N,P['tour'],metric)==P['TSP']==K*bound+N)
    print('LIFT_OK',N,'edges',len(x),'classes',n,'local states',len(mu),
          'rim means',sorted(set(loads)),'LP',primal,'tour',P['TSP'],'ratio',F(P['TSP'],primal))

if __name__=='__main__':
    cap9()
    lifted()
