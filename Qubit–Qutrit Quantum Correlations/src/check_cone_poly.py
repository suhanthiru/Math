"""Independent polynomial calculation of a quadratic-domain Gram certificate.
Use words on 13 commuting letters for all polynomial identities.
"""
from fractions import Fraction
from pathlib import Path
from itertools import combinations_with_replacement as combos
from check_peak_poly import one, Poly, sm, gram, target, require
import json,argparse

def letters(k):
    x=[];y=[];z=[]
    for c in 'jklm':
        for w in combos('abcdefghi',k):
            t=''.join(w)+c
            q=sum((1 if a in 'defj' else -1 if a in 'ghik' else 0) for a in t)%3
            if q==2:continue
            r=one(t)
            if c in 'jk':
                if k==2 and w[1] in 'abc':
                    if w[1]=='a':continue
                    r=r-one('aa'+c)
            else:
                rows=[bool(set(w).intersection(s0)) for s0 in ['aefhi','bdfgi','cdegh']]
                if c=='l' and not (rows[0] and rows[1]):continue
                if c=='m':
                    if not (rows[2] and (rows[0] or rows[1])):continue
                    if not rows[0]:r=r-one(''.join(w)+'l')
            if q==1:z.append(r)
            if q==0:
                u=r.star()
                s=next(iter(one(t).star()))
                if t==s:x.append(r)
                if t[::-1]<s[::-1]:
                    x.append(r+u);y.append(r-u)
    return [x,y,z]

def run(path):
    data=json.loads(Path(path).read_text('ascii'))
    C=Fraction(data['cone']);K=Fraction(data['cost'])
    h=data['h'];A=data['blocks']
    require(type(h)==int and h>0 and C>0 and 0<K<=Fraction(157,43) and len(A)==6,'metadata')
    N,_,rhs=target(K)
    d=sm(one(a+a) for a in 'abc')
    z=sm(one(a) for a in 'abc')
    L=C.denominator*(3*d-z*z)-3*C.numerator*(N-d)
    g,h1=letters(2),letters(1)
    p=sm(gram(a,v) for a,v in zip(A[:3],g))+L*sm(gram(a,v) for a,v in zip(A[3:],h1))
    require(not any((h*rhs-K.denominator*p).values()),'polynomial mismatch')
    print('cone',C,'cost',K,'scale',h,'positive definite orders',list(map(len,A)))
    print('all',sum(1 for v in rhs.values() if v),'nonzero target coefficients agree')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file',nargs='?',default=Path(__file__).resolve().parents[1]/'inputs/cone.json')
    run(p.parse_args().file)
