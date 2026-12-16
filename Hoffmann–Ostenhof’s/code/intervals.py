"""Exact integer checks for the two forbidden intervals, using two evaluations."""
from fractions import Fraction

def margin(p,k):
    a=Fraction(3*(p-k),3*p-k)
    # L(z) is the maximum of its supporting lines on [0,6].
    return sum(max(2**i*(1+j*a-i) for i in range(6)) for j in range(7))-p

def scaled(p,k):
    u=3*(p-k);v=3*p-k
    c=0
    for j in range(7):
        q,r=divmod(j*u,v)
        c+=(v+r)<<q
    return Fraction(c-p*v,v)

def verify():
    for k,lo,hi,m in [(18,39,65,Fraction(2,11)),(12,26,32,Fraction(145,11))]:
        a=[margin(p,k) for p in range(lo,hi+1)]
        if min(a)!=m or m<=0:raise ValueError((k,min(a)))
        for p in range(lo,hi+1):
            if any(margin(p,s)!=scaled(p,s) or margin(p,s)<m for s in range(k+1)):
                raise ValueError(('interpolation',p,k))
        print('p',lo,'through',hi,'k at most',k,'least violation',m)
    tests=0
    for k in range(2,19,2):
        for b in range(2,k+1):
            for s in range(7,2*b-1):
                for p in range(k//2,39):
                    if p+s<66:continue
                    h=max(0,2*b-k)
                    if not (28<=s<=34 and b>=15 and h>=12):
                        raise ValueError(('component',k,b,s,p))
                    for a in range(k//2+h,p+1):
                        if 39<=a+s<=65:continue
                        if not (a+s>=66 and 26<=a-6<=32 and 0<=k-6<=12):
                            raise ValueError(('leaves',k,b,s,p,a))
                        tests+=1
    if not tests:raise ValueError('vacuous arithmetic')
    print(tests,'surviving integer tuples excluded by the leaf calculation')
if __name__=='__main__':verify()
