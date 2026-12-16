"""36 equal-weight walks on the four-label hierarchies in notes/quarter.md.
No external packages. A labelled hierarchy can also be supplied directly.
"""
import json
from pathlib import Path
from collections import Counter,defaultdict
from itertools import permutations,product,combinations
from third_round import hierarchy,require

Q=tuple(range(4))
D=((2,1,0,0),(1,0,1,1),(0,1,1,1),(0,1,1,1))


def minus(p=Q):
    return tuple(tuple(int(p[i]!=j) for j in Q) for i in Q)


def certificates():
    data=json.loads(Path('cert/quarter.json').read_text())
    out={}
    for special,perm,rows in data:
        key=special,tuple(perm)
        require(key not in out and len(rows)==24 and all(type(v) is int and 0<=v<64 for v in rows),'row format')
        table=[(v//16,v//4%4,v%4) for v in rows]
        for a,b,m in [(0,1,D if special else minus()),(1,2,minus()),(0,2,minus(perm))]:
            counts=Counter((r[a],r[b]) for r in table)
            require(all(counts[i,j]==2*m[i][j] for i,j in product(Q,repeat=2)),'marginal count')
        out[key]=table
    require(set(out)==set(product(range(2),permutations(Q))),'incomplete')
    return out


def pair(u,v):return (min(u,v),max(u,v))


def matchset(B):
    a,b,c,d=B
    return [(pair(a,s),pair(t,u)) for s,t,u in [(b,c,d),(c,b,d),(d,b,c)]]


def setup(nodes):
    """Find neighboring interfaces, select the auxiliary matchings."""
    bundles={(i,j):tuple(T.bundles[j]) for i,T in enumerate(nodes) for j in range(3)}
    require(all(len(set(B))==4 for B in bundles.values()),'order four')
    def groups(i,j):
        return [(i,j),(i,(j+1)%3)]
    nextlink=defaultdict(list);forbidden=defaultdict(list)
    links=[];kinds=Counter()
    for i,T in enumerate(nodes):
        for j in (1,2):
            h=T.children[j]
            if h is None:continue
            l,r=groups(i,j);c,d=groups(h,0)
            a,b,w,z=(set(bundles[key]) for key in (l,r,c,d))
            require(a|b==w|z and len(a|b)==8,'interface')
            if len(a&w)<2:w,z,c,d=z,w,d,c
            depth=len(a-w)
            links.append((depth,(i,j),(h,0)))
            if depth==1:
                kinds[i]+=1;kinds[h]+=1
            if depth==2:
                for k,sh in ((l,w),(r,w),(c,a),(d,a)):forbidden[k].append(sh)
            else:
                for u,v in [(l,c),(r,d)]:
                    change={}
                    if depth:
                        x,=set(bundles[u])-set(bundles[v])
                        y,=set(bundles[v])-set(bundles[u])
                        change={x:y,y:x}
                    nextlink[u].append((v,change));nextlink[v].append((u,change))
    require(max(kinds.values(),default=0)<=1,'adjacent single swaps')
    matches={}
    for root,B in bundles.items():
        if root in matches:continue
        for M in matchset(B):
            trial={root:M};fifo=[root];ok=True
            for key in fifo:
                if any((a in sh)==(b in sh) for sh in forbidden[key] for a,b in trial[key]):
                    ok=False;break
                for v,f in nextlink[key]:
                    if v not in trial:
                        trial[v]=tuple(pair(f.get(a,a),f.get(b,b)) for a,b in trial[key])
                        fifo.append(v)
            if ok:matches.update(trial);break
        require(root in matches,'matching path')
    info={}
    def default(i,j):
        a,b=groups(i,j)
        return {pair(x,y):1 for ix,x in enumerate(bundles[a]) for iy,y in enumerate(bundles[b]) if ix!=iy}
    for i,j in bundles:info[i,j]=(0,default(i,j))
    for depth,key,other in links:
        if depth==0:
            info[other]=info[key]
            continue
        for here,there in [(key,other),(other,key)]:
            u,v=groups(*here);c,d=groups(*there)
            w,z=set(bundles[c]),set(bundles[d])
            if depth==1:
                if len(set(bundles[u])&w)<2:w,z=z,w
                def ordered(k,S):
                    x,=set(bundles[k])-S
                    a,b=next(t for t in matches[k] if x in t)
                    return [x,a^b^x]+sorted(set(bundles[k])-{a,b})
                A,B=ordered(u,w),ordered(v,z)
                H={pair(x,y):D[i][j] for i,x in enumerate(A) for j,y in enumerate(B) if D[i][j]}
            else:
                H={pair(x,y):1 for x in bundles[u] for y in bundles[v] if (x in w)!=(y in w)}
                H.update({p:1 for g in (c,d) for p in matches[g]})
            info[here]=(int(depth==1),H)
        def proj(k):
            law=Counter(info[k][1])
            for g in groups(*k):law.update(matches[g])
            return law
        require(proj(key)==proj(other),'projected pairs')
    return bundles,matches,info


def table(i,assignment,cert):
    bundles,match,info=assignment
    j=next((t for t in range(3) if info[i,t][0]),0)
    X,Y,Z=[(i,(j+t)%3) for t in range(3)]
    special,xy=info[X];_,yz=info[Y];_,xz=info[Z]
    if special:
        u,v=next(p for p in xy if xy[p]==2)
        if u not in bundles[X]:u,v=v,u
        def sortB(key,x):
            a,b=next(t for t in match[key] if x in t)
            return [x,a^b^x]+sorted(set(bundles[key])-{a,b})
        A=sortB(X,u);B=sortB(Y,v)
    else:
        A=bundles[X]
        B=[next(y for y in bundles[Y] if pair(x,y) not in xy) for x in A]
    C=[next(z for z in bundles[Z] if pair(y,z) not in yz) for y in B]
    p=tuple(next(t for t,z in enumerate(C) if pair(x,z) not in xz) for x in A)
    rows=[{A[a]:1,B[b]:1,C[c]:1} for a,b,c in cert[special,p]]
    count=Counter()
    for active in [X,Y,Z]:
        for a,b in match[active]:
            for _ in range(2):
                R={a:1,b:1}
                for k in (X,Y,Z):
                    if k!=active:
                        R[bundles[k][count[k]%4]]=2;count[k]+=1
                rows.append(R)
    require(all(sum(w.get(v,0) for w in rows)==12 for k in (X,Y,Z) for v in bundles[k]),'local load')
    return rows


def check(n,E,walks):
    """Verify actual unlabelled walks after gluing."""
    require(len(walks)==36,'number of walks')
    for row in walks:
        require(len(row)==len(E) and all(type(w) is int and w>=0 for w in row),'row')
        adj=[[] for _ in range(n)];degree=[0]*n
        for (u,v,_),w in zip(E,row):
            if w:
                adj[u].append(v);adj[v].append(u);degree[u]+=w;degree[v]+=w
        require(all(s>0 and not s%2 for s in degree),'vertex degrees')
        stack=[0];seen={0}
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:seen.add(v);stack.append(v)
        require(len(seen)==n,'disconnected')
    require(all(sum(w)==12*e[2] for w,e in zip(zip(*walks),E)),'edge loads')


def quarters(n,E,root=0,cert=None,nodes=None):
    if cert is None:cert=certificates()
    edges=[];idx=[]
    for j,(u,v,w) in enumerate(E):
        require(type(w) is int and 1<=w<=4,'weight')
        edges.extend([(u,v)]*w);idx.extend([j]*w)
    if nodes is None:nodes=hierarchy(n,edges,4,root)
    assignment=setup(nodes)
    out=None
    for i in reversed(range(len(nodes))):
        local=table(i,assignment,cert)
        if out is None:
            out=local
        else:
            A,B,K=nodes[i].bundles
            def key(r):return tuple(v for v in A+B if r.get(v,0)%2)
            buckets=defaultdict(list)
            for r in local:buckets[key(r)].append(r)
            for R in out:
                require(buckets[key(R)],'parity masks')
                S=buckets[key(R)].pop()
                for v in K:R[v]=S.get(v,0)
    walks=[]
    for R in out:
        row=[0]*len(E)
        for v,w in R.items():row[idx[v]]+=w
        walks.append(row)
    check(n,E,walks)
    return walks


if __name__=='__main__':
    print(len(certificates()),'tables, all projections verified')
