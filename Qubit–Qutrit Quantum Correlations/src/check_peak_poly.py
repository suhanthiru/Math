"""Exact quartic identity with 13 formal letters. We treat complex
conjugate entries as independent indeterminates and expand both sides
by plain multiplication. Only the matrix sign check uses python-flint.
"""
import json, argparse
from pathlib import Path
from itertools import combinations_with_replacement as combos
from fractions import Fraction
from flint import fmpz_mat
from collections import Counter

# Strings are monomials sorted in the usual alphabetic order.
class Poly(Counter):
    def __add__(x,y):
        t=x.copy();t.update(y);return t
    def __sub__(x,y):
        t=x.copy();t.subtract(y);return t
    def __rmul__(x,y):
        if type(y) is int:return Poly({k:c*y for k,c in x.items()})
        return NotImplemented
    def __mul__(x,y):
        r=Poly()
        for k,a in x.items():
            for l,b in y.items():r[''.join(sorted(k+l))]+=a*b
        return r
    def star(x):
        t='abcghidefkjlm'
        return Poly({''.join(sorted(t[ord(c)-97] for c in k)):v for k,v in x.items()})
def one(s):
    return Poly({s:1})
def sm(items):
    y=Poly()
    for x in items:y.update(x)
    return y
def rect(a,b,c):
    return [[a[0],b[2],c[1]],[c[2],a[1],b[0]],[b[1],c[0],a[2]]]
def mm(X,Y):
    return [[sm(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]
def tr(M):return sm(M[i][i] for i in range(3))
def real(x):return x+x.star()
def target(cost):
    a,b,c=([one(w) for w in s] for s in ('abc','def','ghi'))
    S=rect(a,b,c)
    v=[Poly(),one('l'),one('m')]
    z=[Poly()]*3
    d=[one('j')]*3;dc=[one('k')]*3
    D=rect(z,d,dc);F=rect(v,z,z)
    H=rect(v,d,dc)
    U=mm(S,H);V=mm(H,S)
    skew=sm((u-v)*(u-v).star() for p,q in zip(U,V) for u,v in zip(p,q))
    W=mm(S,S);N=tr(W)
    mF=tr(mm(W,F));mD=tr(mm(W,D))
    var=N*tr(mm(W,mm(F,F)))-mF*mF
    corr=N*real(tr(mm(W,mm(D,F))))-2*(mF*mD)
    return N,W[0][0],cost.denominator*(N*skew-3*corr)+3*cost.numerator*var
def vectors(k):
    x=[];y=[];z=[]
    for c in 'jklm':
        for w in combos('abcdefghi',k):
            # f1 needs a factor from row/column 1, f2 from row/column 2.
            if c=='l' and not set(w).intersection('bdfgi'):continue
            if c=='m' and not set(w).intersection('cdegh'):continue
            t=''.join(w)+c
            q=sum((1 if a in 'defj' else -1 if a in 'ghik' else 0) for a in t)%3
            r=one(t)
            if q==1:z.append(r)
            if q==0:
                u=r.star();s=next(iter(u))
                if t==s:x.append(r)
                if t[::-1]<s[::-1]:
                    x.append(r+u);y.append(r-u)
    return [x,y,z]
def require(cond,msg):
    if not cond:raise ArithmeticError(msg)
def gram(M,v):
    n=len(v)
    require(n==len(M) and all(len(row)==n and all(type(h)==int for h in row) for row in M),'order')
    A=fmpz_mat(M)
    require(A==A.transpose(),'symmetry')
    require(all(t>0 for t in (-A).charpoly().coeffs()),'positive definite')
    p=Poly()
    for i,a in enumerate(v):
        for j,b in enumerate(v):
            if M[i][j]:p.update(M[i][j]*(a.star()*b))
    return p
def run(path):
    data=json.loads(Path(path).read_text('ascii'))
    A=data['blocks'];h=data['h'];peak=Fraction(data['peak']);cost=Fraction(data['cost'])
    require(type(h)==int and h>0 and 0<peak<1 and 0<cost<=Fraction(157,43) and len(A)==6 and data['second'] is False,'metadata')
    N,p0,p=target(cost)
    L=peak.denominator*p0-peak.numerator*N
    exact=sm(gram(a,v) for a,v in zip(A[:3],vectors(2)))+L*sm(gram(a,v) for a,v in zip(A[3:],vectors(1)))
    diff=h*p-cost.denominator*exact
    require(not any(diff.values()),'polynomial mismatch')
    print('peak',peak,'cost',cost,'scale',h,'positive definite orders',list(map(len,A)))
    print('all',sum(1 for k in p.values() if k),'nonzero target coefficients agree')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file',nargs='?',default=Path(__file__).resolve().parents[1]/'inputs/peak.json')
    run(p.parse_args().file)
