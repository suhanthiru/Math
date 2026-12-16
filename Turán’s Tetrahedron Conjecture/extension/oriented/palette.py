"""Homogeneous cubic certificate for the colouring rule sum mod 3 in {0,1}.

The cap on a,b,c is 2/3. Objective errors always include all triples
INSIDE a class, subject only to tetrahedron-freeness. No root flag assumptions.
"""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from collections import Counter
from functools import cache
if not __debug__:raise RuntimeError('Run with assertions enabled')
M=F(1,3)
S=(M,M,M)
def mix(x,y,t):
    return tuple(a+(b-a)*t for a,b in zip(x,y))
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def clip(P,f):
    R=[]
    for p,q in zip(P,P[1:]+P[:1]):
        a,b=f(p),f(q)
        if a>=0:R.append(p)
        if a*b<0:R.append(mix(p,q,a/(a-b)))
    return R
def nonflat(x,y,z):
    return (x[0]-z[0])*(y[1]-z[1])!=(x[1]-z[1])*(y[0]-z[0])
def triangles(mode):
    e=[tuple(F(i==j) for j in range(3)) for i in range(3)]
    P=e
    for i in range(3):
        P=clip(P,lambda x: 2*sum(x)-3*x[i])
        j=(i+1)%3
        if mode[i]==0:
            P=clip(P,lambda x:x[j]-x[i])
        elif mode[i]==1:
            P=clip(P,lambda x:x[i]-x[j])
            P=clip(P,lambda x:3*x[j]-2*x[i])
        else:
            P=clip(P,lambda x:2*x[i]-3*x[j])
    if S in P:
        a=P.index(S);P=P[a:]+P[:a]
    for i in range(1,len(P)-1):
        if nonflat(P[0],P[i],P[i+1]):
            yield (P[0],P[i],P[i+1])
def halves(t):
    x,y,z=t
    a,b,c=[mix(i,j,F(1,2)) for i,j in [(x,y),(y,z),(z,x)]]
    if x==S:
        return ((x,a,mix(a,c,F(1,2))),(x,mix(a,c,F(1,2)),c),(a,y,b),(c,b,z),(a,b,c))
    return ((x,a,c),(a,y,b),(c,b,z),(a,b,c))
def verify(retain=F(1,100),gap=F(0)):
    stats=Counter()
    for mode in product(range(3),repeat=3):
        @cache
        def obj(x):
            a,b,c=x
            g=F(5,9)*sum(x)**3-6*a*b*c-3*(a*a*b+b*b*c+c*c*a)
            u=F(0)
            for (a,b),k in zip(((a,b),(b,c),(c,a)),mode):
                if k==1:u+=F(9,8)*a*(a-b)**2
                if k==2:u+=a*a*(F(5,8)*a-F(3,4)*b)
            return (1-retain)*g-u-gap*sum(x)*sum((x[i]-x[i-1])**2 for i in range(3))
        def trilinear(x,y,z):
            return (obj(add(add(x,y),z))-obj(add(x,y))-obj(add(x,z))-obj(add(y,z))+obj(x)+obj(y)+obj(z))/6
        def scan(t,level):
            q=tuple(trilinear(*p) for p in combinations_with_replacement(t,3))
            p=tuple(obj(x) for x in t)
            assert min(p)>=0 and all(x==S or y>0 for x,y in zip(t,p)),(mode,t,p)
            if min(q)>=0:
                stats[level]+=1
                return
            assert level<12,(mode,t)
            for a in halves(t):scan(a,level+1)
        for t in triangles(mode):
            stats['cells']+=1
            scan(t,0)
    print('retain',retain,'gap',gap,'triangles, by depth',stats,flush=True)
if __name__=='__main__':
    verify()
    verify(F(0),F(1,1000))
