"""Exercise the two-mark switch on a concrete nonbipartite cubic Cayley graph.

The graph is defined by three pairs of 2 x 2 matrices, reduced modulo 5
and simultaneous negation. Edges are ordered by lexicographic endpoint
pair after a deterministic breadth-first numbering in generator order.
"""
from collections import Counter
import json
from pathlib import Path
from flows import valid

I=(1,0,0,1)
X=((0,1,4,0),(2,0,4,3),(2,1,0,3))
Y=((0,1,4,0),(1,3,1,4),(2,2,0,3))
def neg(x):return tuple(-v%5 for v in x)
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
def norm(x):return min(x,(neg(x[0]),neg(x[1])))
def times(x,y):return norm((mul(x[0],y[0]),mul(x[1],y[1])))
unit=norm((I,I))
z=norm((neg(I),I))
gen=list(zip(X,Y))
def check(p,*why):
    if not p: raise ValueError(why)
def build():
    for a,b,c,d in X+Y:check((a*d-b*c)%5==1,'not in SL')
    check(len(set(map(norm,gen)))==3 and all(times(x,x)==unit and norm(x)!=unit for x in gen))
    vertices=[unit]; index={unit:0}; adj=[]
    for v in vertices:
        row=[]
        for x in gen:
            t=times(v,x)
            if t not in index:index[t]=len(vertices);vertices.append(t)
            row.append(index[t])
        adj.append(row)
    check(all(adj[u][i]==v for v,row in enumerate(adj) for i,u in enumerate(row)))
    return adj,[index[times(v,z)] for v in vertices]

def pair(u,v):return (u,v) if u<v else (v,u)
def girth(adj):
    # Vertex transitivity: for girth it is enough to look at one root.
    dist=[-1]*len(adj);par=[None]*len(adj)
    q=[0]; dist[0]=0;best=len(adj)+1;bip=True
    for u in q:
        for v in adj[u]:
            if dist[v]<0:
                q.append(v);dist[v]=dist[u]+1;par[v]=u
            elif par[u]!=v and par[v]!=u:
                best=min(best,1+dist[u]+dist[v])
                if dist[u]==dist[v]:bip=False
    return best,bip

def faces(adj,i,j):
    L=[-1]*len(adj);V=[]
    for u in range(len(adj)):
        if L[u]!=-1:continue
        C=[];v=u
        while True:
            check(L[v]==-1,'not a circuit')
            L[v]=len(V);C.append(v)
            v=adj[v][i if len(C)%2 else j]
            if v==u:break
        check(len(C)%2==0);V.append(C)
    return L,V

def even_factor(n,E,M):
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        if (u,v) not in M:
            adj[u].append((v,j));adj[v].append((u,j))
    check(all(len(row)==2 for row in adj))
    x=[1]*len(E);comps=[];L=[-1]*n
    for u in range(n):
        if L[u]!=-1:continue
        prev=None;v=u;C=[]
        while True:
            check(L[v]==-1,'factor')
            L[v]=len(comps);C.append(v)
            dest,j=next((w,a) for w,a in adj[v] if a!=prev)
            x[j]=1+len(C)%2+1;prev=j;v=dest
            if v==u:break
        check(len(C)%2==0,'odd complementary circuit')
        comps.append(C)
    check(valid(n,E,x),'assignment from factor')
    return L,comps,x

def run():
    adj,Z=build(); n=len(adj); g,b=girth(adj)
    check(n==7200 and not b and g==9,'order, girth or bipartiteness')
    E=sorted((u,v) for u,row in enumerate(adj) for v in row if u<v)
    idx={e:i for i,e in enumerate(E)}
    F=[faces(adj,i,j) for i,j in ((0,1),(0,2),(1,2))]
    check(all(len(C)==60 and all(Z[v]==C[(j+30)%60] for j,v in enumerate(C))
              for _,V in F for C in V),'half-turn')
    for (L,V),a,b in zip(F,[2,1,0],[(1,2),(0,2),(0,1)]):
        check(all(L[v]!=L[adj[v][a]] for v in range(n)),'old chord')
        for k in b:
            counts=Counter(zip(L,F[k][0]))
            check(set(counts.values())=={4},'intersection')
    u=0;v=adj[0][0]
    P=F[0][1][0];Q=F[1][1][0]
    check(P[:2]==Q[:2]==[u,v] and P[30:32]==Q[30:32]==[Z[u],Z[v]])
    W=P[:32]+Q[32:]
    check(len(set(W))==len(W)==60,'switch circuit')
    turns=[pair(a,b) for a,b in zip(W,W[1:]+W[:1])]
    M={e for e in E if adj[e[0]][0]==e[1]}
    check(all((e in M)==(j%2==0) for j,e in enumerate(turns)),'not alternating')
    neigh=[{F[2][0][a] for a in C} for C in [P,Q]]
    singles=neigh[0]^neigh[1]
    check(len(singles)==22 and list(map(len,neigh))==[15,15],'incident faces')
    newM=M^set(turns)
    L,V,x=even_factor(n,E,newM)
    check(L[u]==L[Z[u]],'marks apart')
    check(Counter(map(len,V))=={60:94,62:1,382:1,558:2},'new factor')
    witnesses={}
    for s in (1,2):
        hits=[(a,b) for a,b in turns if adj[a][s]==b and F[2][0][a] in singles]
        check(len(hits)==11 and all(L[a]==L[b] for a,b in hits),'chords')
        e=hits[0]
        i=idx[e]; a,b=e; C=V[L[a]]
        k=C.index(a);C=C[k:]+C[:k]
        arc=C[:C.index(b)+1]
        y=x.copy();y[i]=0
        for p,q in zip(arc,arc[1:]):y[idx[pair(p,q)]]^=1
        check(valid(n,E,y,i),'deletion witness')
        witnesses['ABC'[s]]={'chord':e,'edge_id':i,'arc_vertices':arc,
                             'all_single_hits':hits,'deleted':''.join(map(str,y))}
    base=[adj[p].index(q)+1 for p,q in E]
    check(valid(n,E,base),'base assignment')
    out={'n':n,'girth':g,'bipartite':False,'generators':gen,'old_face_length':60,
         'incident_BC_counts':[len(t) for t in neigh],
         'symmetric_difference_size':len(singles),'W':W,'new_lengths':dict(Counter(map(len,V))),
         'witnesses':witnesses}
    print(json.dumps({k:v for k,v in out.items() if k not in ['generators','W','witnesses']},sort_keys=True))
    print('chord and deletion witnesses',{k:v['edge_id'] for k,v in witnesses.items()})
    for tag,s in [('canonical',base),('changed',x)]:
        out[tag]=''.join(map(str,s))
    Path('certificates/cayley.json').write_bytes((json.dumps(out,indent=1)+'\n').encode('ascii'))

if __name__=='__main__':run()
