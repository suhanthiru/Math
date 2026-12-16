"""Integer-mass connector packing without copying the rows.

Each initial mass represents repetitions of the same graphic matroid
after contraction of the prescribed edge set. The solver tries shortest
augmentations, coalescing equal states. Either output has an independent
elementary certificate, so the checker needs no matroid algorithm.
"""
from collections import Counter,deque,defaultdict
from itertools import combinations

def require(b,*q):
    if not b:raise ValueError(q)

def indices(s):
    while s:
        a=s&-s;s-=a;yield a.bit_length()-1

def blocks(n,E,f):
    P=[1<<i for i in range(n)]
    for i in indices(f):
        u,v=E[i]
        a,b=P[u],P[v]
        if a!=b:
            for j in indices(a|b):P[j]=a|b
    return tuple(P)

def count(n,E,f):
    # Explicit flood, independent of the compressed representation.
    G=[[] for _ in range(n)]
    for e,(a,b) in enumerate(E):
        if f>>e&1:G[a].append(b);G[b].append(a)
    seen=set();num=0
    for i in range(n):
        if i in seen:continue
        num+=1
        stack=[i];seen.add(i)
        while stack:
            u=stack.pop()
            for v in G[u]:
                if v not in seen:stack.append(v);seen.add(v)
    return num

def check(n,E,law,cap,out):
    m=len(E);full=1<<m
    require(len(cap)==m and all(type(t)is int and t>=0 for t in cap))
    require(all(type(t)is int and t>0 and 0<=f<full for f,t in law.items()))
    if 'violation' in out:
        B,x,y=out['violation']
        require(0<=B<full)
        require(x==sum((count(n,E,f|B)-1)*w for f,w in law.items()))
        require(y==sum(c for i,c in enumerate(cap) if not (B>>i&1)) and x>y)
        return False
    hist=Counter();total=[0]*m
    for f,g,w in out['terms']:
        require(type(w)is int and w>=1 and not f&g and 0<=g<full and f in law)
        hist[f]+=w
        require(count(n,E,f|g)==1)
        for i in indices(g):total[i]+=w
    require(hist==law and all(a<=b for a,b in zip(total,cap)))
    return True

def solve(n,E,law,cap):
    m=len(E);room=list(cap)
    # Contract each free graph to its partition; retain original identities
    # only for lifting the final tree weights.
    index={};parts=[];orig=[]
    for f,w in sorted(law.items()):
        P=blocks(n,E,f)
        if P not in index:
            index[P]=len(index);parts.append(P);orig.append([])
        orig[index[P]].append([f,w])
    ends=[[(P[u].bit_length()-1,P[v].bit_length()-1) for u,v in E] for P in parts]
    sizes=[len(set(P))-1 for P in parts]
    groups={};items={};lookup=defaultdict(set);edges=[set() for i in E]
    def arcs(g):
        j,t=g;D=ends[j]
        c=list(range(n));p=[0]*n
        for i in indices(t):
            a,b=D[i];a,b=c[a],c[b]
            require(a!=b,'cycle')
            h=p[D[i][0]]^p[D[i][1]]^(1<<i)
            for v in range(n):
                if c[v]==b:c[v]=a;p[v]^=h
        A=[]
        for i,(u,v) in enumerate(D):
            if c[u]!=c[v]:A.append((i,-1))
            elif not (t>>i&1):
                A.extend((i,x) for x in indices(p[u]^p[v]))
        return A
    def change(group,w):
        if group not in groups:
            require(w>0)
            items[group]=arcs(group)
            for x,y in items[group]:
                lookup[x,y].add(group);edges[x].add(y)
            groups[group]=0
        groups[group]+=w
        require(groups[group]>=0)
        if not groups[group]:
            for x,y in items.pop(group):
                lookup[x,y].remove(group)
                if not lookup[x,y]:edges[x].remove(y)
            del groups[group]
    for j,row in enumerate(orig):
        change((j,0),sum(w for f,w in row))
    need=sum(sizes[j]*w for (j,t),w in groups.items())
    steps=0
    while need:
        steps+=1
        seen={e:None for e,v in enumerate(room) if v}
        q=deque(seen)
        while q:
            e=q.popleft()
            if -1 in edges[e]:
                seen[-1]=(e,next(iter(lookup[e,-1])))
                break
            for y in sorted(edges[e]):
                if y not in seen:
                    seen[y]=(e,next(iter(lookup[e,y])));q.append(y)
        if -1 not in seen:
            B=sum(1<<i for i in seen)
            x=sum((len(set(blocks(n,E,B|f)))-1)*w for f,w in law.items())
            y=sum(z for i,z in enumerate(cap) if not B>>i&1)
            require(x>y,'invalid cut',x,y)
            return dict(violation=[B,x,y],steps=steps)
        pivot=-1;delta={};batch=need
        while seen[pivot] is not None:
            a,h=seen[pivot];batch=min(batch,groups[h])
            delta[h]=delta.get(h,0)^(1<<a)^((1<<pivot) if pivot>=0 else 0)
            pivot=a
        batch=min(batch,room[pivot]);require(batch>0)
        room[pivot]-=batch;need-=batch
        for h in delta:change(h,-batch)
        for (j,t),v in delta.items():change((j,t^v),batch)
    result=[]
    for (j,t),w in groups.items():
        require(t.bit_count()==sizes[j])
        while w:
            f,x=orig[j][-1];z=min(x,w)
            result.append([f,t,z])
            w-=z
            if z==x:orig[j].pop()
            else:orig[j][-1][1]-=z
    require(not any(orig))
    return dict(terms=result,steps=steps)

def test():
    from random import Random
    from forest_union import connect
    rng=Random(1357);ok=bad=0
    for r in range(400):
        n=rng.randrange(3,10)
        E=list(combinations(range(n),2));m=len(E)
        free=Counter({rng.getrandbits(m)&rng.getrandbits(m):rng.randrange(1,10)
                      for _ in range(rng.randrange(2,9))})
        cap=[rng.randrange(7) for e in E]
        out=solve(n,E,free,cap)
        good=check(n,E,free,cap,out)
        trees,v=connect(n,E,list(free.elements()),cap)
        require(good==(trees is not None))
        if good:ok+=1
        else:bad+=1
    print('WEIGHTED_FOREST_TEST feasible',ok,'violations',bad)
if __name__=='__main__':test()
