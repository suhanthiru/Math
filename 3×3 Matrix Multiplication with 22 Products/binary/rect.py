"""A separate F2 classification for the 2x3 by 3x3 quotient.

Directly enumerate graph cliques, then solve with one integer bit per pair
in the smaller 9x6 matrix space. No Rust code or decoded flat database.
"""
from geo import *
from time import monotonic
import sys

def action6():
    # Split a 2x3 into two three-bit rows. Under a row-basis change
    # the new rows are distinct nonzero combinations of the two rows.
    for g in GL:
        t=[mul(i,g) for i in range(8)]
        for a,b in permutations((1,2,3),2):
            h=[]
            for i in range(64):
                x,y=t[i&7],t[i>>3]
                r=[0,x,y,x^y]
                h.append(r[a]|r[b]<<3)
            yield h

def graph(G):
    rows=list(tab())
    vertices=set();blocked=set()
    for label in [248,249,88,91,92]:
        _,lb,U=rows[label]
        assert lb==14 and set(range(8)).issubset(span(U))
        h=sorted({x>>3 for x in span(U)}-{0})
        assert len(h)==(1 if label>=248 else 3)
        for perm in G:
            line=tuple(sorted(perm[x]for x in h))
            if len(h)==1:vertices.add(line[0])
            else:blocked.add(line)
    assert vertices==set(range(1,64)) and len(blocked)==245
    full=sum(1<<i for i in vertices)
    adj=[full^(1<<i) for i in range(64)]
    for t in blocked:
        for x,y in permutations(t,2):adj[x]&=~(1<<y)
    return full,adj

def profiles(G,stat):
    full,adj=graph(G)
    need=[(sum(1<<i for i in range(1,64)if dot(x,i)),3*rank(x))for x in range(1,64)]
    need.sort(key=lambda x:-x[1])
    low=sum(1<<x for x in range(1,64)if rank(x)==1)
    done=set()
    def rec(s,m,k):
        if k==0:
            stat['cliques']+=1
            if s in done:return
            for x,r in need:
                if (s&x).bit_count()<r:return
            labs=list(bits(s));stat['classes']+=1
            orbit={sum(1<<g[i]for i in labs)for g in G}
            stat['oriented']+=len(orbit);done.update(orbit)
            yield tuple(labs)
            return
        while m.bit_count()>=k:
            high=m&~low
            z=high&-high if high else m&-m
            m^=z
            yield from rec(s|z,m&adj[z.bit_length()-1],k-1)
    yield from rec(0,full,15)

def term(b,c):return sum(b<<(9*i)for i in bits(c))
def target6(x):
    # 6 columns indexed by (k,i) for 0<=k<3 and 0<=i<2.
    return sum(1<<(9*(2*k+h//3)+3*(h%3)+k)for h in bits(x)for k in range(3))
def pack(c):return sum(1<<(2*(h//3)+h%3-1)for h in bits(c)if h%3)
def unpack(c):return sum(1<<(3*(h//2)+h%2+1)for h in bits(c))
def roots():
    seen=set()
    for b in range(1,512):
        for c in range(1,64):
            if (b,c)in seen:continue
            yield b,c
            d=unpack(c)
            seen.update((mul(b,g),pack(mul(inv[g],d))) for g in GL)
    assert len(seen)==511*63

WM=(1<<64)-2
BM=sum(1<<(64*j) for j in range(1,512))
ALL=BM*WM
PAR=[sum(1<<y for y in range(64) if dot(y,u)) for u in range(64)]
@lru_cache(maxsize=8000)
def constraints(m):
    cols=[(m>>(9*j))&511 for j in range(6)]
    row_space=span(basis(sum(dot(c,1<<i)<<j for j,c in enumerate(cols))for i in range(9)))
    inside=sum(1<<c for c in row_space if c)
    r=len(row_space).bit_length()-1
    bx=span(cols);assert len(set(bx))==1<<r
    # Each repeated preimage gives the same mask for that column.
    tight=0;slack=BM*inside
    for u,x in enumerate(bx):
        if x:
            tight|=(PAR[u]&inside)<<(64*x)
            slack|=WM<<(64*x)
    return r,tight,slack

def nullity(a):
    return 6-len(basis((a>>(9*j))&511 for j in range(6)))

def complete(p,stat,RO):
    # Breadth across slices, depth across the 15 products. Each slice
    # independently constrains all remaining products simultaneously.
    initial=[(sum(1<<i for i,x in enumerate(p) if dot(f,x)),target6(f))for f in range(1,64)]
    pairs=[None]*15
    def rec(left,ms):
        stat['nodes']+=1
        if not left:
            assert not any(y for m,y in ms)
            stat['sat']+=1
            yield [(x<<3,b,unpack(c))for x,(b,c)in zip(p,pairs)]
            return
        universe=RO if left==32767 else ALL
        domains={j:universe for j in bits(left)}
        for m,y in ms:
            k=m.bit_count()
            if k==0:
                if y:return
                continue
            if k>7:continue
            r,t,s=constraints(y)
            if k<r:return
            if k>r+1:continue
            row=t if k==r else s
            for j in bits(m):
                domains[j]&=row
                if not domains[j]:return
        j=min(domains,key=lambda j:domains[j].bit_count())
        for z in bits(domains[j]):
            b,c=divmod(z,64)
            pairs[j]=b,c
            a=term(b,c);bit=1<<j
            yield from rec(left^bit,[(m^bit,y^a)if m&bit else(m,y)for m,y in ms])
    yield from rec(32767,initial)

def span_check(s):
    # Compare with every rank-one matrix via exact elimination into the
    # span, independently of direct enumeration by the other verifier.
    from crosslift import eliminator,solve
    v=[term(b,a>>3)for a,b,c in s]
    p,k=eliminator(v)
    assert not k
    found=set()
    for a in range(1,64):
        for b in range(1,512):
            if solve(p,term(b,a)) is not None:found.add((a,b))
    assert found=={(a>>3,b)for a,b,c in s}
    return len(found)
def correspond(s,stored):
    # Enumerate the GL2 x GL3 action on the first factor; then try
    # the full inner GL3, requiring simultaneous equality of triples.
    std=[1+(a<<4)+(b<<7)for a,b in permutations((1,2,3),2)]
    for i,row in enumerate(stored):
        other=dict((x,(u,v))for x,u,v in row);assert len(other)==15
        for p in std:
            for q in GL:
                if any(mul(mul(p,x),inv[q])not in other for x,u,v in s):continue
                for g in GL:
                    if all(other[y]==(b,c)for y,b,c in (action(p,q,g,t)for t in s)):
                        return i+1,p,q,g
    raise ValueError("unmatched solution")
def references():
    saved=[]
    for line in Path(__file__).with_name('projected410.txt').read_text().splitlines():
        u=list(map(int,line.split()))
        saved.append(list(zip(u[::3],u[1::3],u[2::3])))
    assert len(saved)==2
    return saved
def main():
    timer=monotonic();G=list(action6());assert len(G)==1008
    stat=Counter();cases=list(profiles(G,stat))
    print('enumeration',dict(stat),monotonic()-timer,flush=True)
    if '--profiles'in sys.argv:return
    RO=sum(1<<(64*b+c)for b,c in roots())
    print('roots',RO.bit_count(),flush=True)
    reference=references();matches=Counter()
    for j,p in enumerate(cases):
        for s in complete(p,stat,RO):
            from uppers import check
            check({410:s})
            k=span_check(s)
            i,a,b,g=correspond(s,reference);matches[i]+=1
            print('success',j,'span',k,'correspondence',i,a,b,g,flush=True)
        if j%40==0:print('progress',j,stat['nodes'],monotonic()-timer,flush=True)
    assert stat==Counter(cliques=472962,classes=454,oriented=350784,nodes=31590,sat=8)
    assert set(matches)=={1,2}
    print('matches',dict(matches))
    print('total',dict(stat),'time',monotonic()-timer,flush=True)
if __name__=='__main__':main()

