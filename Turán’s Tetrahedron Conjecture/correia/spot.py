"""Full S7 cross-check, direct sampling and rational bounds, stdlib only."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial as fac
from pathlib import Path
from struct import unpack_from
from functools import cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")
D = 63_000_000_000_000_000_000
S = 50_000_000
C = 100_000_000_000
t = F(55731,100000)
B = F(13712639322115603,24605275456776000)
triples = sorted(combinations(range(7),3),key=lambda e:e[::-1])

def encode(edges, order):
    n=len(order)
    return sum(1<<i for i,abc in enumerate(triples) if abc[2]<n
               and frozenset(order[j] for j in abc) in edges)

def decode(mask):
    return {frozenset(e) for i,e in enumerate(triples) if mask>>i&1}

data = Path("cert.bin").read_bytes()
weights = [unpack_from("<5q",data,40*i) for i in range(1024)]
offset = 40960
lookup={k:{} for k in (1,3,5)}

for _ in range(26):
    k,typ,n,d = unpack_from("<4i",data,offset)
    masks=unpack_from(f"<{n}i",data,offset+16)
    offset+=16+4*n
    m=(7+k)//2
    labellings={encode(decode(typ),order) for order in permutations(range(k))}
    for h in masks:
        row=unpack_from(f"<{d}i",data,offset)
        offset+=4*d
        for tail in permutations(range(k,m)):
            f=encode(decode(h),tuple(range(k))+tail)
            assert lookup[k].setdefault(f,(len(labellings),row))==(len(labellings),row)
assert offset==len(data)

@cache
def contribution(k,x,y):
    if x not in lookup[k]:
        assert y not in lookup[k]
        return 0
    mult,u=lookup[k][x]
    mult2,v=lookup[k][y]
    assert mult==mult2
    return mult*sum(a*b for a,b in zip(u,v,strict=True))
def direct(h):
    edges=decode(h)
    assert all(any(frozenset(t) not in edges for t in combinations(q,3)) for q in combinations(range(7),4))
    L=Counter()
    wb=ws=0
    for p in permutations(range(7)):
        for k in lookup:
            m=(k+7)//2
            f,g=encode(edges,p[:m]),encode(edges,p[:k]+p[m:])
            L[k]+=contribution(k,f,g)
        w=weights[encode(edges,p[:5])][0]
        wb+=w*int(frozenset([p[0],p[5],p[6]]) in edges)
        ws+=w
    out=[F(D*L[k],fac(7)*S*S) for k in lookup]+[F(wb,48),F(ws,48)]
    assert all(x.denominator==1 for x in out)
    return tuple(map(int,out))

# Collision stress test on a single edge, all 3^7 assignments, p=6/27.
# The first five slots are fixed and the last two complete the rooted edge.
def sampling():
    count=total=weighted=mean=0
    for p in product(range(3),repeat=7):
        edges={frozenset(e) for e in triples if len({p[i] for i in e})==3}
        w=weights[encode(edges,range(5))][0]
        count+=1
        total+=len(edges)
        weighted+=w*int(frozenset([0,5,6]) in edges)
        mean+=w
    assert F(total,35*count)==F(2,9)
    assert weighted*9==2*mean
    print("Single-edge sample", count,total,weighted,mean)

if __name__=="__main__":
    sampling()
    orig=8588886016
    expected=(1576859126445288720,4281139147587682200,7736690093283993900)
    terms=direct(orig)
    assert terms[:3]==expected
    wb,ws=terms[-2:]
    T=F(D,105*C)*(wb-t*ws)
    assert T==-1884728709467997840
    M=F(orig.bit_count(),35)+F(sum(expected)+T,D)
    assert M==F(35109959657848966980,D)
    assert 1+F(min(map(sum,weights)),5*C)>0 and M<t
    assert t+(M-t)/(1+F(max(map(sum,weights)),5*C))==B
    print("Published maximizer",orig,*terms,"DT",T,"M",M,"B",B)
    if Path("hosts.txt").is_file():
        import sys
        watch=set(map(int,sys.argv[1:]))
        seen=set()
        for i,line in enumerate(open("hosts.txt",encoding="ascii")):
            h,*rest=map(int,line.split())
            if h in watch or i%111113==0:
                assert direct(h)==tuple(rest[:-1])
                seen.add(h)
        assert i+1==1295600 and watch<=seen
        print("Full S7 checks passed",len(seen),"masks",*sorted(seen))
