"""Exact audits for Thinning and Allmono. Python 3 stdlib, no solvers."""
from itertools import combinations,combinations_with_replacement as combs,product
from fractions import Fraction as F
from math import isqrt
from functools import cache

def constants():
    c=F(12,25);g=F(5,9);p=F(61,100);v=F(159,1000)
    assert g*g<F(260,841)<F(4,9) and F(4,27)/F(260,841)==F(841,1755)<c
    assert c*c*F(12,11)**3<g*g
    assert c*c*(F(12,11)+F(3,2))**3*F(3,8)**2<1
    for y in (F(1,100),F(1,2)):
        assert y>F(17,2000) and (y-F(17,2000))**2>c*c*(2*y)**3
    assert v*v>F(5,200) and (3+2*p+2*p*v+p*p/100)**2<32*p
    assert 9*c*v<4 and c+2*p*p/10<g
    for s in [F(i,800) for i in range(801)]:
        w=max(1-s,(1+s)/2)
        d=max(0,3*s-1)/(1+s)
        assert w>=F(2,3) and 1-(1-s)/w==d
        if s<=F(3,8):assert d<=F(1,11)
        if s>F(1,3):assert d<2*p*(s-v)-p*p/100
    print('scalar endpoints and grid ok')

@cache
def box(v):
    # Outward rational intervals for sqrt(v) with coincident exact endpoints.
    p=10**30
    a=isqrt((v.numerator*p*p)//v.denominator)
    lower=F(a,p)
    return lower,lower if lower*lower==v else F(a+1,p)

def local():
    test=[F(0),F(1,100),F(1,6),F(1,3),F(1,2),F(1),F(2),F(5),F(8),F(25),F(101)]
    count=0
    for l in combs(test,3):
        for bits in product((0,1),repeat=3):
            # bits[i] is the edge opposite vertex i.
            v=lambda i,j:1+l[i]+l[j]
            # alpha_ij = l_j/(1+l_i+l_j+sqrt(1+l_i+l_j))
            alpha=lambda i,j:l[j]/(v(i,j)+box(v(i,j))[0])
            left=right=0
            for i in range(3):
                j,k=(i+1)%3,(i+2)%3
                if not(bits[k] and bits[j]):continue
                left+=1-box((1+l[i])**2/(v(i,j)*v(i,k)))[1]
                right+=alpha(i,j)*alpha(i,k)/2
            if all(bits):
                left-=1-box(1/(v(0,1)*v(0,2)*v(1,2)))[0]
            assert left>=right,(l,bits,left,right)
            count+=1
    print('interval-certified local triangle and wedge inequalities',count)

def charges():
    count=0
    for S in product((0,1),repeat=3):
        if all(S):continue
        edges=list(combinations(range(3),2))
        inside=[S[i]*S[j] for i,j in edges]
        for a,b in product(product((0,1),repeat=3),repeat=2):
            if not(any(a) and any(b)):continue
            if any(v and not(x or y) for x,y,v in zip(a,b,inside)):continue
            val=sum(a)+sum(b)-sum(inside)
            assert val>=(1 if sum(S)==2 else 2)
            count+=1
    print('two covers, split among three slots',count)

def table(w):
    n=len(w);W=sum(w);p=list(combs(range(n),2));t=list(combs(range(n),3))
    tr=[sum(1<<ix for ix,b in enumerate(p) if b in set(combinations(a,2))) for a in t]
    # Each repeated colour contributes multiplicity on sampling.
    weight=[w[i]*w[j]*w[k]*({1:1,2:3,3:6}[len({i,j,k})]) for i,j,k in t]
    h3=[sum({1<<t.index(b) for b in combinations(a,3)}) for a in combs(range(n),4)]
    H=[(v,sum(weight[i] for i in range(len(t)) if v>>i&1)) for v in range(1<<len(t))
       if all(v&s!=s for s in h3)]
    N=1<<len(p)
    cov=[sum(1<<j for j,edges in enumerate(tr) if g&edges) for g in range(N)]
    total={m:max(z for v,z in H if not(v&~m)) for m in set(cov)}
    best=lambda z:max(e for v,e in H if not(v&~z))
    e=[sum(w[i]*w[j]*(1+(i!=j)) for t,(i,j) in enumerate(p) if g>>t&1) for g in range(N)]
    cliques=[]
    for g in range(N):
        cliques.append(max(sum(w[i] for i in range(n) if m>>i&1) for m in range(1<<n)
            if all(g>>t&1 or not(m>>i&m>>j&1) for t,(i,j) in enumerate(p))))
    return p,H,cov,total,e,cliques

def finite(x,y):
    S=sum(x);n=len(x)
    assert sum(y)<=S and min(x+y)>0
    p,H,G,M,e,_=table(x)
    t,T,K,_,ell,omega=table(y)
    def face(i,j):
        return x[i]*x[j]*(1+(i!=j))
    pairs=[[(i,j,3*face(i,j)) for k,(i,j) in enumerate(p) if g>>k&1] for g in range(len(e))]
    Q=[3*S*e[g]-M[G[g]] for g in range(len(e))]
    covers={}
    total=tests=outside=0
    for a in product(range(len(K)),repeat=n):
        mask=K[a[0]]
        common=a[0]
        for m in a[1:]:
            mask&=K[m];common&=m
        if mask not in covers:
            covers[mask]=max(v for h,v in T if not(h&~mask))
        q=covers[mask]
        cost=3*sum(x[i]*ell[k] for i,k in enumerate(a))-q
        for g,L in enumerate(pairs):
            total+=1
            smax=max((omega[a[i]|a[j]] for i,j,_ in L),default=0)
            if 2000*q<=51*S**3 or 8*smax<=3*S or covers[mask]==max(v for h,v in T if not(h&~K[common])):
                tests+=1
                gap=Q[g]+cost-sum(b*omega[a[i]|a[j]] for i,j,b in L)
                assert gap>=0 and (not g or gap>0),(x,y,g,a,q,gap)
            else:
                outside+=sum(b*omega[a[i]|a[j]] for i,j,b in L)>Q[g]+cost
    print('laws',x,y,'tested',tests,'of',total,'other diagnostic violations',outside)

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    constants();local();charges()
    for p in [((1,1,1),(2,1)),((2,3,4),(5,4)),((4,5),(3,3,3)),((7,2),(2,1,5))]:
        finite(*p)
