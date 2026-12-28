"""Class cuts, local completion costs, and three ordinary walks on the obstruction."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from check_charges import components


def host():
    edges=[]
    colors=[]
    arms=[]
    for k in range(3):
        a=2+4*k
        q=[0,a,a+1,a+2,a+3,1]
        group=[]
        for j in range(5):
            if not j%2:
                group.append(len(edges))
                colors.append(k)
                edges.append((q[j],q[j+1]))
            else:
                colors.extend(i for i in range(3) if i!=k)
                edges.extend([(q[j],q[j+1])]*2)
        arms.append(group)
    assert len(edges)==21
    for i in range(14):
        assert {c for c,e in zip(colors,edges) if i in e}==set(range(3))
        assert components(set(range(14))-{i},[e for e in edges if i not in e])==1
    return edges,colors,arms


def classes(E,arms):
    cuts={frozenset(i for i,(u,v) in enumerate(E) if (S>>u^S>>v)&1) for S in range(1,1<<13)}
    assert min(map(len,cuts))==2
    assert all(frozenset(pair) in cuts for g in arms for pair in combinations(g,2))
    count=0
    for mask in range(512):
        B={i for k,i in enumerate(sum(arms,[])) if mask>>k&1}
        j=sum(max(0,len(B.intersection(g))-1) for g in arms)
        assert components(range(14),[e for i,e in enumerate(E) if i not in B])>=1+j
        count+=1
    print("Class-deletion patterns",count)


def local():
    n=0
    for d in product(range(3),repeat=3):
        tri=[2-d[(i+1)%3]-d[(i+2)%3]+d[i] for i in range(3)]
        if any(t<0 or t%2 for t in tri):continue
        assert sum(k!=1 for k in d) in (1,3)
        assert all(tri[j]==0 for i in range(3) if d[i]==2 for j in range(3) if j!=i)
        for added in product(range(4),repeat=3):
            deg=[sum(added)-added[i] for i in range(3)]
            s=sum(d[i]==2 and deg[i]>0 for i in range(3))
            flips=sum(d[i]==1 and deg[i]%2 for i in range(3))
            assert sum(added)>=2*s-4*int(1 not in d)-flips
            n+=1
    print("Corner and added parity checks",n)


def ordinary(E,colors,L):
    ports=[[] for _ in range(14)]
    paths=[]
    n=42
    for i,(u,v) in enumerate(E):
        p=[2*i]+list(range(n,n+L-1))+[2*i+1]
        n+=L-1
        paths.append(list(zip(p,p[1:])))
        ports[u].append((2*i,colors[i]))
        ports[v].append((2*i+1,colors[i]))
    total=Counter()
    tri={tuple(sorted((a,b))) for group in ports for (a,_),(b,_) in combinations(group,2)}
    assert not tri.intersection(tuple(sorted(e)) for path in paths for e in path)
    for c in range(3):
        W=Counter()
        for i,path in enumerate(paths):
            for u,v in path:W[tuple(sorted((u,v)))]=1+int(colors[i]==c)
        for group in ports:
            for (a,u),(b,v) in combinations(group,2):
                if c in (u,v):W[tuple(sorted((a,b)))]=1
        degree=Counter()
        for (a,b),v in W.items():
            degree[a]+=v
            degree[b]+=v
        assert all(degree[a] in (2,4) for a in range(n))
        assert components(range(n),W)==1
        total.update(W)
    assert all(t==(2 if e in tri else 4) for e,t in total.items())
    assert len(total)==42+L*21
    print("Ordinary cover, spoke length and order",L,n)


def main():
    E,colors,arms=host()
    classes(E,arms)
    local()
    for L in [1,3,45]:
        ordinary(E,colors,L)
    assert F(14-2,2*14-2)/21==F(2,91)
    assert F(45-2-3*14,21*(4*45-2))==F(1,3738)
    for L in range(3,1000,2):
        for parity in [0,2]:
            row=[parity if i%2==0 else 2-parity for i in range(L)]
            assert row[0]==row[-1]
            assert sum(k+1 for k in row)>=2*L-2


if __name__=="__main__":
    main()
