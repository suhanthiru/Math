"""Exact tests for the disjoint-block shadow inequality.
All checks use integers or Fraction. No solver or imported project file.
"""
from itertools import combinations as pair, combinations_with_replacement as multisets, product
from fractions import Fraction as F
from collections import Counter
def local():
    N=0
    for a,b,c,d in product((0,1), repeat=4):
        if a*b*c*d:continue
        assert a<=3-b-c-d
        assert a*b<=2-c-d
        N+=1
    print('four-slot inequalities',N)
def q(t):return (1-2*t)/(1-t)
def phi(a,b,free):return a-b/2 if free else a*q(b)-b*q(b)**2/(2*q(a))
def verify():
    # Direct integer partitions with unit denominator at most 32.
    for free in (False,True):
        n=eq=0
        for d in range(1,33):
            U=d//(2 if free else 4)
            f=[F(i,d) for i in range(U+1)]
            P=[[phi(a,b,free)*b*b for b in f] for a in f]
            def go(seq,space,e,w):
                nonlocal n,eq
                if seq:
                    n+=1
                    z=3*w-f[seq[0]]**3
                    assert z>=0 and z*z>=4*e**3
                    eq+=int(z*z==4*e**3)
                    assert (z*z==4*e**3)==(len(seq)==1)
                for b in range(1,min(space,seq[-1] if seq else U)+1):
                    go(seq+(b,),space-b-(b if free and not seq else 0),e+f[b]**2,
                       w+f[b]**3+sum((P[a][b] for a in seq),F(0)))
            go((),d,F(0),F(0))
        print('partitions',free,n,eq,flush=True)
def arithmetic():
    # On q>=3 corners the elementary square difference (1+5q/16)^2-q-1/2
    # is increasing and positive at 3. All univariate identities are checked
    # as polynomial identities by testing more distinct points than the degree.
    for j in range(12):
        s=F(j,60)
        assert phi(F(1,4),s,False) == F(1,4)-s+s*s*(F(5,4)-2*s)/(1-s)**2
        assert (F(5,4)-2*s)-F(5,4)*(1-s)**2==s*(2-5*s)/4
        x=F(j,11)
        assert (2-x+F(10,16)*x*x)-F(8,5)==F(5,8)*(x-F(4,5))**2
        assert 3*x*(1+F(5,16)*x*x-F(11,12)*x)-1==(15*x**3-44*x*x+48*x-16)/16
        y=x+3
        assert (16+5*y)**2-256*y-128==25*x*x+54*x+65
    assert F(8,5)**2>F(5,2)
    assert 88**2<4*45*48 and 15*3**3-44*3**2*4+48*3*16-16*64>0
    assert F(3,4)**2<F(4,7)
    print('endpoint polynomial checks passed')
def equality():
    # 0,1,2 are ordinary colours, 3,4,5 the special blocks.
    A=set()
    def expected(t):
        X=[a%3 for a in t]
        if len(set(X))==3:return True
        if len(set(X))==1:return sum(v>=3 for v in t)==2
        i=sorted(X)[1]
        j=next(u for u in X if u!=i)
        if (j-i)%3==1:return not all(v>=3 for v in t if v%3==i)
        return all(v>=3 for v in t)
    def true(a):return (a+(a>=3))%3
    def arrow(a,b):return (true(b)-true(a))%3==(2 if max(a,b)>=3 else 1)
    for t in multisets(range(6),3):
        ok=len(set(map(true,t)))>=2 and not any(all(arrow(t[i],t[j]) for j in range(3) if j!=i) for i in range(3))
        assert expected(t)==ok
        if ok:A.add(t)
    for t in multisets(range(6),4):
        assert not all(q in A for q in pair(t,3))
    for u in range(13):
        w=(12-u,)*3+(u,)*3
        count=sum(w[i]*w[j]*w[k] for i,j,k in product(range(6),repeat=3) if tuple(sorted((i,j,k))) in A)
        assert 9*count==5*sum(w)**3
    print('six-colour equality, accepted multisets',len(A),'weight tests',13)
if __name__=='__main__':
    local()
    arithmetic()
    equality()
    verify()
