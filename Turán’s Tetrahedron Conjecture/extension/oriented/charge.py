"""Independent finite tests of the charging inequalities. Pure standard library.
Check all four-point labelled graphs with loops, with several vertex laws, at
all priority orders by relabelling. Then check a six-point family of oriented
triple systems allowing arbitrary internal triples, maximizing over omissions.
"""
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement as cr,product
from math import isqrt
import sys
if not __debug__:raise RuntimeError('assertions required')
def graphs():
    n=4
    V=range(n)
    panels=list(cr(V,2))
    laws=list(product([1,2],repeat=n))+[(1,1,5,13),(1,3,8,14),(9,2,3,1)]
    count=0
    nearest=(10000,None)
    for code in range(1<<len(panels)):
        G=[[0]*n for _ in V]
        for i,(a,b) in enumerate(panels):G[a][b]=G[b][a]=code>>i&1
        covered=[(i,j,k) for i,j,k in cr(V,3) if G[i][j] or G[i][k] or G[j][k]]
        for w in laws:
            W=sum(w)
            e=sum(w[a]*w[b]*G[a][b] for a,b in product(V,repeat=2))
            # r[i] is scaled by 3 W^2. Mark one of the earliest type.
            r=[0]*n
            for i,j,k in covered:
                r[i]+=w[j]*w[k]*(1 if i==k else 3 if i==j or j==k else 6)
            assert all(0<=x<=3*W*W for x in r)
            R=sum(x*w[i] for i,x in enumerate(r))
            S=sum(x*x*w[i] for i,x in enumerate(r))
            assert 12*W*W*(3*W*e-R)>=S
            if e:
                rat=Q(3*W*W*(3*W*e-R),S)
                assert rat>Q(1,4)
                if rat<nearest[0]:nearest=(rat,(code,w))
                # Extra stress test of the stronger, conjectural square-root cost.
                # The lower integer square root gives a rigorous upper bound.
                T=10**10
                up=sum(w[i]*(3*W*T-isqrt((9*W*W-3*r[i])*T*T)) for i in V)
                assert 2*up<=3*T*e
            count+=1
    print('labelled graphs and laws',count,'minimum ratio',nearest)
def f(a,b):
    if b>=a:return Q(0)
    if 3*b>=2*a:return Q((a-b)**2,b)
    return Q(4*a-5*b,4)
def templates():
    V=range(6)
    groups=[(0,1),(2,3),(4,5)]
    cross=[(x,y) for x,y in combinations(V,2) if x//2!=y//2]
    assert len(cross)==12
    tests=0
    for w in [(1,1,1,1,1,1),(1,2,1,2,1,2),(1,3,1,1,2,1)]:
        W=sum(w); assert W%3==0
        u=W//3
        a=[sum(w[j] for j in pair) for pair in groups]
        L=Q(sum(q**3-3*u*q*q for q in a)+6*u**3,3)
        eq=win=na=cases=0
        for code in range(4096):
            G=[[0]*6 for _ in V]
            for i,(x,y) in enumerate(cross):
                if code>>i&1:x,y=y,x
                G[x][y]=1
            b=[sum(w[j]*G[i][j] for j in V) for i in V]
            rhs=sum(w[i]*(a[i//2]*f(a[i//2],b[i])-(b[i]-u)**2) for i in V)-L
            score=0
            for x,y,z in cr(V,3):
                if x//2==z//2:continue
                if G[x][y]*G[x][z]+G[y][x]*G[y][z]+G[z][x]*G[z][y]:continue
                score+=(3 if x==y or y==z else 6)*w[x]*w[y]*w[z]
            assert score==W**3-sum(x**3 for x in a)-3*sum(w[i]*b[i]**2 for i in V)
            # In a two-colour class, both double types would give K4.
            # For each possible retained double xxy, choose the cheapest
            # required omission for each external singleton independently.
            # Ignoring additional square constraints can only raise the maximum.
            opts=[]
            for pair in groups:
                choices=[0]
                for x,y in (pair,pair[::-1]):
                    gain=3*w[x]**2*w[y]
                    for z in V:
                        if G[x][z]:
                            gain-=3*w[z]*min(w[x]**2,2*w[x]*w[y])
                    choices.append(gain)
                opts.append(choices)
            target=15*u**3
            for delta in product(*opts):
                value=score+sum(delta)
                assert 3*rhs>=value-target
                if rhs<=0:
                    win+=1
                    assert value<=target
                    if value==target:
                        eq+=1
                        assert all(t==0 for t in delta) and all(t==u for t in b)
                tests+=1
            cases+=1
        print('law',w,'orientations',cases,'meet scalar test (with internal choices)',win,'tight before square test',eq)
    print('oriented cases with internal choices',tests)
if __name__=='__main__':graphs();templates()
