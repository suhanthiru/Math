"""Exact integer checks of the Pauli remainder counterexamples.
Only the real and imaginary parts of the input are needed.
"""
from itertools import product
from math import prod
from fractions import Fraction as F

def zlist(n):
    t={(0,0):1,(1,1):1}
    a={(0,1):1,(1,0):-1}
    if n==3:
        A=[((0,),t),((2,),a)]
        B=[((1,),t)]
    else:
        assert n==4
        A=[((0,2),t),((1,2),a)]
        B=[((2,0),{(0,0):1,(1,1):-1}),((2,1),{(0,1):1,(1,0):1})]
    X={u+v:x for u,h in A for v,x in h.items()}
    Y={u+v:y for u,h in B for v,y in h.items()}
    assert not set(X)&set(Y)
    return X,Y
def pair(x,y):
    r={};s={}
    for i,j in product(set(x)|set(y),repeat=2):
        a=x.get(i,0);b=y.get(i,0);c=x.get(j,0);d=y.get(j,0)
        r[i,j]=a*c-b*d
        s[i,j]=a*d+b*c
    return r,s
def evaluate(r):
    d=e=c=0
    for ((i,j),x),((k,l),y) in product(r.items(),repeat=2):
        if not x*y:continue
        D=E=C=1
        for a,b,f,g in zip(i,j,k,l):
            u=(a==f and b==g);v=(a==g and b==f);p=(a==b and f==g)
            D*=2*u-v;E*=2*p-u;C*=p+u-v
        d+=x*y*D;e+=x*y*E;c+=x*y*C
    return d,e,c

def direct(n,x,y,skew):
    val=F(0)
    for mask in product((0,1),repeat=n):
        T={}
        for L,R,s in ([(x,y,1),(y,x,-1)] if skew else [(x,x,1),(y,y,1)]):
            for (i,h),(j,g) in product(L.items(),R.items()):
                if any(a!=b and f for a,b,f in zip(i,j,mask)):continue
                key=tuple((a,b) for a,b,f in zip(i,j,mask) if not f)
                T[key]=T.get(key,0)+s*h*g
        val+=(-F(1,2))**sum(mask)*sum(v*v for v in T.values())
    return val
if __name__=='__main__':
    assert __debug__
    for n,want in [(3,(140,-20,72)),(4,(352,-160,128))]:
        x,y=zlist(n)
        d,e,c=tuple(a+b for a,b in zip(*map(evaluate,pair(x,y))))
        assert (d,e,c)==want
        qp=direct(n,x,y,False);qj=direct(n,x,y,True)
        assert qp==F(d+e,2**(n+1)) and qj==F(d-e,2**(n+1))
        assert 0<qp<F(c,2**n) and qj>0
        print(n,'squared norms',len(x),len(y),'D E C',d,e,c,'D+E-2C',d+e-2*c,
              'q(P)',qp,'q(J)',qj,'attempted lower bound',F(c,2**n))
    print('passed')
