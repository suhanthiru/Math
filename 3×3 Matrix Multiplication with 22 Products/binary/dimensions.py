"""Verify the short computations for dimensions 6, 7 and 8."""
from itertools import combinations_with_replacement
from collections import Counter
from geo import tab,span,perp,basis,bits,tr,dot,rank
def support(fs):
    b=[v>>(j*3)&7 for v in fs for j in range(3)]
    c=[tr(v)>>(j*3)&7 for v in fs for j in range(3)]
    return 3*len(basis(b)),3*len(basis(c))
def triples(fs):
    # One W plus six ordinary terms. For every f, check the sum
    # of the individual matrix ranks against rank of the target.
    ranks=[3*rank(z)for z in span(fs)]
    out=Counter()
    sets=list(combinations_with_replacement(range(1,8),6))
    counts=[tuple(sum(dot(j,x)for x in s)for j in range(8))for s in sets]
    for a in range(1,8):
        for x in range(1,8):
            if x>=x^a:continue
            need=[r-(2 if dot(a,j)else dot(x,j))for j,r in enumerate(ranks)]
            n=sum(all(y>=z for y,z in zip(row,need))for row in counts)
            if n:out[a]+=n
    return out
def corner():
    # Normalize the two disjoint diagonal 3-by-3 blocks to identity.
    # Test all nonzero rank-one changes z such that P0+z is idempotent.
    def apply(a,b,x):
        return (x&7)^(dot(b,x)*a)
    count=Counter()
    for a in range(1,64):
        for b in range(1,64):
            if not all(apply(a,b,apply(a,b,1<<j))==apply(a,b,1<<j)for j in range(6)):continue
            assert (a<8 or not a&7) and (b<8 or not b&7)
            if (a<8)==(b<8):assert dot(a,b)
            count[a>=8,b>=8]+=1
    assert sorted(count.values())==[28,28,49,49]
    print('Diagonal and off-diagonal updates',count)
def main():
    assert __debug__
    data=list(tab())
    for k,bound,expect in [(6,9,[18,19,21,22,26,42]),(7,6,[4,6]),(8,3,[1])]:
        keys=[j for j,r,s in data if len(s)==k and r<bound+1]
        assert keys==expect
        for j in keys:
            _,r,s=data[j]
            assert r==bound
            d=perp(s);b,c=support(d)
            print(j,b,c,flush=True)
            if k==7:assert sorted([b,c])==([3,6]if j==4 else[6,6])
            if k==6 and j not in [19,22]:assert max(b,c)==9
    assert set(perp(data[19][2]))=={256,128,32}
    assert set(perp(data[22][2]))=={256,160,16}
    assert set(perp(data[6][2]))=={128,32}
    for i in (19,22):
        z=triples(perp(data[i][2]))
        print('W profiles at',i,sum(z.values()),z)
        assert sum(z.values())==(682 if i==19 else 0)
    corner()
    ordinary=[0,2,4,5,8,11,13,16,19,20]
    for d in range(7):assert ordinary[d]<=2*d+1
    assert 4+ordinary[7]==20
    print('Small quotient checks passed.')
if __name__=='__main__':main()

