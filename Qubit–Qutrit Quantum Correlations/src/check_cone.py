"""Polynomial grid and positive pivots for the square-root criterion.
This path depends only on Python's standard library.
"""
from itertools import combinations_with_replacement as combos
from pathlib import Path
from fractions import Fraction as F
from argparse import ArgumentParser
from check_peak import need, pd, point, quad
import json

def features(n):
    star=(0,1,2,6,7,8,3,4,5,10,9,11,12)
    q=(0,0,0,1,1,1,-1,-1,-1,1,-1,0,0)
    U=[];V=[];W=[]
    for j in range(9,13):
        for c in combos(range(9),n):
            # A feature is a monomial minus another (possibly absent) monomial.
            w=c+(j,)
            other=()
            if j>10:
                rows=[i for i in range(3) if any(s==i or (s>=3 and s%3!=i) for s in c)]
                if j-10 not in rows[1:]:continue
                if rows[0]!=0:other=c+(10+rows[0],)
            elif n==2 and c[-1]<3:
                if c==(0,0):continue
                other=(0,0,j)
            k=sum(q[x] for x in w)%3
            if k==1:W.append((w,other,1))
            if k==0:
                a=w[::-1]
                b=tuple(sorted((star[i] for i in w),reverse=True))
                if a==b:U.append((w,other,1))
                elif a<b:
                    U.append((w,other,2))
                    V.append((w,other,2))
    return U,V,W

def evaluate(x,gr,A):
    def xyz(f):
        w,d,m=f
        # Gaussian integer arithmetic.
        def product(v):
            if not v:return 0,0
            a,b=1,0
            for j in v:
                y,z=x[j];a,b=a*y-b*z,a*z+b*y
            return a,b
        a,b=product(w)
        c,d=product(d)
        return m*(a-c),m*(b-d)
    U,V,W=gr
    w=[xyz(h) for h in W]
    return (quad(A[0],[xyz(v)[0] for v in U])+quad(A[1],[xyz(v)[1] for v in V])
           +quad(A[2],[v[0] for v in w])+quad(A[2],[v[1] for v in w]))

def run(file):
    d=json.loads(Path(file).read_text('ascii'))
    A=d['blocks'];h=d['h']
    p=F(d['cone']);k=F(d['cost'])
    need(p>0 and 0<k<=F(157,43) and type(h) is int and h>0 and len(A)==6,'metadata')
    print('cone',p,'cost',k,'scale',h,'positive pivot counts',[pd(m) for m in A])
    g=features(1);w=features(2)
    count=0
    for m in combos(range(9),4):
        v=[m.count(i) for i in range(9)]
        a=v[:3]
        l=p.denominator*(3*sum(t*t for t in a)-sum(a)**2)-6*p.numerator*sum(t*t for t in v[3:])
        for t in combos(range(4),2):
            r=[t.count(i) for i in range(4)]
            z,N,p0,b,c=point(v,r)
            y=evaluate(z,w,A[:3])+l*evaluate(z,g,A[3:])
            need(k.denominator*y==h*(b*k.denominator+c*k.numerator),('identity',m,t))
            count+=1
    print(count,'integer tests passed')

if __name__=='__main__':
    arg=ArgumentParser()
    arg.add_argument('file',nargs='?',default=Path(__file__).resolve().parents[1]/'inputs/cone.json')
    run(arg.parse_args().file)
