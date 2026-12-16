"""Black trees with cyclic edge connectivity five.

The fixed five-port piece is checked independently by spanning-tree
elimination and by the general Klein backtracker. Every cut in the
piece is checked. The tree and the auxiliary cubic graph can be large.
"""
from collections import Counter
from itertools import product, permutations
from pathlib import Path
import gzip
import json

from flows import valid, flow
from black_trees import ball, trees, tree_adj, color, require

PINS = [0,15,16,17,2]
POLE = [(0,10),(0,11),(1,7),(1,11),(1,12),(2,8),(2,12),(3,9),(3,12),
        (3,13),(4,10),(4,14),(4,15),(5,11),(5,15),(5,18),(6,16),
        (6,17),(6,18),(7,13),(7,16),(8,13),(8,14),(9,14),(9,17),(10,18)]
BAD = [18]
N = (2*len(POLE)+len(PINS))//3
require(N*3==2*len(POLE)+5)
C=(1,2,3)

def cut_check():
    low=[0]*N
    for v,u in POLE:
        v,u=max(u,v),min(u,v)
        low[v]|=1<<u
    full=(1<<N)-1
    pins=sum(1<<u for u in PINS)
    boundary=bytearray(full+1)
    least=100
    for m in range(1,full+1):
        x=m.bit_length()-1
        boundary[m]=boundary[m^(1<<x)]+3-2*(low[x]&m).bit_count()
        if m.bit_count()>=3:
            require(boundary[m]>=5,'small cut',m)
        if m<full:
            least=min(least,boundary[m]-(m&pins).bit_count())
    require(least>=2 and boundary[full]==5,'internal cut',least)
    require(Counter([v for e in POLE for v in e]+PINS)==Counter({v:3 for v in range(N)}))
    print('checked subsets',full,'minimum internal cut',least)

def count_values(hole,word):
    # Delete the hole first. Determine all tree values by conservation.
    # Reject any zero. This is an independent check of nonextension.
    A=[[] for _ in range(N)]
    for j,(a,b) in enumerate(POLE):
        if j==hole:continue
        A[a].append((b,j))
        A[b].append((a,j))
    q=[0];seen={0};T=[]
    for u in q:
        for v,j in A[u]:
            if v in seen:continue
            q.append(v);seen.add(v);T.append((v,u,j))
    require(len(q)==N,'disconnected deletion')
    other=sorted(set(range(len(POLE)))-{j for v,u,j in T}-{hole})
    r=[0]*N
    for v,d in zip(PINS,word,strict=True):
        r[v]^=d
    ok=0
    for f in product(C,repeat=len(other)):
        sums=r.copy()
        for j,d in zip(other,f):
            u,v=POLE[j]
            sums[u]^=d;sums[v]^=d
        for a,b,_ in reversed(T):
            if not sums[a]:break
            sums[b]^=sums[a]
        else:
            if sums[0]==0:ok+=1
    return ok

def table():
    # One representative of each orbit under relabeling.
    base=[w for w in product(C,repeat=5) if w[0]==1 and
          next((x for x in w if x!=1),0)==2 and w[0]^w[1]^w[2]^w[3]^w[4]==0]
    equal=[w for w in base if w[0]==w[1]]
    require((len(base),len(equal))==(10,3))
    answer={};corr=Counter()
    def test(h,w,want):
        v=flow(N,POLE,h,list(zip(PINS,w)))
        require((v is not None)==want,'pole',h,w)
        if h is None or not want:
            count=count_values(h,w)
            require(bool(count)==want,'tree check',h,w,count)
            corr['possible' if want else 'impossible']+=1
        if want:
            for a,b,c in permutations(C):
                t=(0,a,b,c)
                state=tuple(t[k] for k in w)
                result=tuple(t[k] for k in v)
                require(valid(N,POLE,result,h,list(zip(PINS,state))))
                answer[h,state]=result
    for w in base:test(None,w,w in equal)
    for h in range(len(POLE)):
        for w in equal:test(h,w,h not in BAD)
    for i in (2,3,4):
        for c in (1,2):
            w=[1,1,c,c,c]
            w[i]=0
            test(None,tuple(w),True)
    require(len(answer)==18*(1+len(POLE)-len(BAD))+27,len(answer))
    print('pole extension table',len(answer),'labeled witnesses','tree audit',dict(corr))
    return answer

def cycle_edge(i,m):
    return tuple(sorted((i%m,(i+1)%m)))

def skeleton(m):
    # A cycle and diameters. The first m edges are the cycle.
    return [cycle_edge(i,m) for i in range(m)]+[(i,i+m//2) for i in range(m//2)]

def skeleton_flow(m,J,h=None):
    # A Hamiltonian cycle missing h. Use two diameters if h is on
    # the ordinary perimeter. Toggle one arc of the Hamiltonian cycle.
    A=[[] for _ in range(m)]
    F=set(J[:m])
    if h is not None and h<m:
        i=h%m
        for k in (i,i+m//2):F.remove(cycle_edge(k,m))
        F.add(J[m+i%(m//2)])
        F.add(J[m+(i+1)%(m//2)])
    for j,(v,u) in enumerate(J):
        if (v,u) in F:
            A[v].append((u,j));A[u].append((v,j))
    root=0 if h is None else J[h][0]
    v=root;prev=-1;arc=h is not None
    labels=[3]*len(J);seen=set()
    while v not in seen:
        seen.add(v)
        if h is not None and v==J[h][1]:arc=False
        u,j=next((u,j) for u,j in A[v] if u!=prev)
        labels[j]=(1+(len(seen)%2))^(3 if arc else 0)
        v,prev=u,v
    if h is not None:labels[h]=0
    require(len(seen)==m and v==root and valid(m,J,labels,h))
    return labels

def build(T,solutions,extra=True):
    A=tree_adj(T)
    require(all(len(row) in (1,3) for row in A))
    leaves=[i for i,row in enumerate(A) if len(row)==1]
    inner=[i for i,row in enumerate(A) if len(row)==3]
    L=len(leaves);m=L+L%2;B=len(T)
    require(L>=3 and len(inner)==L-2)
    n=N*L+2*len(inner)+L%2
    E=[(N*i+a,N*i+b) for i in range(L) for a,b in POLE]
    black=[i*len(POLE)+j for i in range(L) for j in BAD]
    start=len(E)
    M=[]
    for b in range(2):
        label={v:N*i+PINS[b] for i,v in enumerate(leaves)}
        label.update({v:N*L+2*j+b for j,v in enumerate(inner)})
        M.append([label[i] for i in range(len(A))])
        E.extend((label[v],label[w]) for v,w in T)
    black+=list(range(start,len(E)))
    J=skeleton(m)
    star=[[] for _ in range(m)]
    for j,(a,b) in enumerate(J):
        for u in (a,b):star[u].append(j)
    def at(i,j):
        if i==L:return n-1
        return N*i+PINS[2+star[i].index(j)]
    offset=len(E)
    E.extend((at(a,j),at(b,j)) for j,(a,b) in enumerate(J))
    require(len({tuple(sorted(e)) for e in E})==len(E)==3*n//2)
    require(Counter(u for e in E for u in e)==Counter({v:3 for v in range(n)}))
    for i,v in enumerate(leaves):
        pin_edges=[start+b*B+A[v][0][1] for b in range(2)]+[offset+j for j in star[i]]
        U=set(range(i*N,(i+1)*N))
        require([next(w for w in E[j] if w in U)-i*N for j in pin_edges]==PINS)
        require({j for j,(a,b) in enumerate(E) if (a in U)!=(b in U)}==set(pin_edges))
    for b in range(2):
        S=set(M[b])
        require({tuple(sorted(e)) for e in E if set(e)<=S}==
                {tuple(sorted((M[b][u],M[b][v]))) for u,v in T})
    # Check every shore used to add the two tree equations.
    for j,(u,v) in enumerate(T):
        q=[u];side={u}
        for w in q:
            for other,k in A[w]:
                if k!=j and other not in side:
                    q.append(other);side.add(other)
        S={f[v] for f in M for v in side if len(A[v])==3}
        out={k for k,(a,b) in enumerate(E) if (a in S)!=(b in S)}
        for v in side:
            if len(A[v])==1:
                k=A[v][0][1]
                out^={start+k,start+B+k}
        require(out=={start+j,start+B+j},'uncancelled edges',j,out)
    x,y=color(A)
    answers={}
    for hole in [None,*sorted(set(range(len(E)))-set(black))]:
        yJ=skeleton_flow(m,J,hole-offset if hole is not None and hole>=offset else None)
        values=[]
        for i,v in enumerate(leaves):
            z=A[v][0][1]
            state=(x[z],y[z],*(yJ[j] for j in star[i]))
            h=hole%len(POLE) if hole is not None and hole//len(POLE)==i else None
            values.extend(solutions[h,state])
        values+=x+y+yJ
        require(valid(n,E,values,hole),'wrong extension',hole)
        if extra:answers['base' if hole is None else str(hole)]=''.join(map(str,values))
    print('leaves',L,'n',n,'black',len(black),'white',len(E)-len(black),flush=True)
    return dict(tree=T,edges=E,n=n,black=black,embedded_vertices=M,flows=answers)

def main():
    cut_check()
    s=table()
    z={'pins':PINS,'internal_edges':POLE,'exceptional':BAD,'witnesses':[
        [i,''.join(map(str,w)),''.join(map(str,f))] for (i,w),f in s.items()]}
    check=[]
    for T in trees(12):
        if len(T)>=3 and all(len(row)!=2 for row in tree_adj(T)):
            check.append(build(T,s))
    print('trees through order 12',len(check))
    big=build(ball(5),s)
    data=json.dumps(dict(pole=z,examples=check,radius=5,ball=big),separators=(',',':'))
    with Path('certificates/five_trees.json.gz').open('wb') as out:
        with gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as fp:
            fp.write(data.encode('ascii'))

if __name__=='__main__':
    main()
