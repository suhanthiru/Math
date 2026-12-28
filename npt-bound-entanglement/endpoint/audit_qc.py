"""Independent integer audit with bit masks and direct compression. No local imports."""
from itertools import product, combinations_with_replacement
N=32
ALL=(1<<N)-1

def words(b,party):
    for active,t in product(range(N),range(2)):
        x=[(sum(((active>>r)&(p>>r)&1) for r in range(5))+t+party)%2 for p in range(N)]
        x[active]=2 if b else t
        yield tuple(x)

def bits(x,y):
    off=[]
    a=b=0
    for s in range(N):
        r=x[s];k=y[s]
        off.append(0 if r==k else 3*r+k)
        if r==k==1:a|=1<<s
        if r==k==2:b|=1<<s
    # Oriented off-diagonal units get distinct nonzero 3-bit codes.
    mask=[sum(((k>>j)&1)<<s for s,k in enumerate(off)) for j in range(3)]
    assert all(0<=k<8 for k in off)
    return (*mask,a,b,x,y)
def collect():
    frames=[[set(words(b,i)) for b in range(2)] for i in range(2)]
    for f in frames:
        assert len(f[0])==len(f[1])==64 and f[0].isdisjoint(f[1])
    dy=[bits(x,y) for b in range(2) for x in sorted(frames[0][b]) for y in sorted(frames[1][b])]
    Q=[[[0]*9 for _ in range(9)] for s in range(N)]
    count=0
    for t,(i,j,k,a,b,x,y) in enumerate(dy):
        m=(i|j|k)
        for ii,jj,kk,aa,bb,xx,yy in dy[t:]:
            d=(i^ii)|(j^jj)|(k^kk)
            if d and (d&(d-1)):continue
            count+=1
            factor=1 if (x==xx and y==yy) else 2
            dz=(a^aa)|(b^bb)
            positions=range(N) if d==0 else (d.bit_length()-1,)
            for site in positions:
                left=ALL^(1<<site)
                w=1<<(m&left).bit_count()
                if (dz&left).bit_count()%2:w=-w
                h=3*x[site]+y[site];l=3*xx[site]+yy[site]
                Q[site][h][l]+=w
                if factor==2:Q[site][l][h]+=w
    print('Scanned',len(dy)*(len(dy)+1)//2,'upper triangular pairs. Retained',count,flush=True)
    return Q
def direct(Q):
    pairs=list(combinations_with_replacement(range(3),2))
    G=[[0]*6 for j in range(6)]
    # G is the local compressed value MINUS the initial value.
    # h=sum |w|^2 and P=h I - w w^*. Expand 2 P_ik P_lj - P_ij P_lk.
    h=[(i,i,1) for i in range(3)]
    def P(a,b):return (h if a==b else [])+[(a,b,-1)]
    def add(A,B,z):
        for i,j,u in A:
            for k,l,v in B:
                G[pairs.index(tuple(sorted((i,k))))][pairs.index(tuple(sorted((j,l))))]+=z*u*v
    res=0
    for i,j,k,l in product(range(3),repeat=4):
        r=Q[3*i+j][3*k+l]
        if r:
            add(P(i,k),P(l,j),2*r)
            add(P(i,j),P(l,k),-r)
            res+=r*(2*(i==k and l==j)-(i==j and l==k))
    assert res*2048==417*(1<<N)
    add(h,h,-res)
    # Split off the target (1/12) h^2 and a positive multiple of
    # (|w0|^2-|w1|^2)^2. The remaining matrix is strictly diagonally dominant.
    G=[[12*v for v in row] for row in G]
    add(h,h,-(1<<N))
    a=[(0,0,1),(1,1,-1)]
    add(a,a,-13_500_000_000)
    assert G==[list(r) for r in zip(*G)]
    least=min(G[j][j]-sum(abs(x) for k,x in enumerate(G[j]) if j!=k) for j in range(6))
    assert least>0,least
    return least
if __name__=='__main__':
    Q=collect()
    print('Rank, uncompressed q=417/2048 and direct uniform compression bound checked on',
          len(Q),'sites. Minimum row surplus',min(map(direct,Q)))
