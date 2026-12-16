"""Sanity checks of the link bound with an independent set. Standard library."""
from replaylink import *
def rows():
    count=0
    for s in range(8):
        for i in V:
            j,k=sorted(set(V)-{i})
            for a in V:
                avoid=sum(arm(b,c) for b,c in product(V,repeat=2) if face(s,3*i+a,3*j+b,3*k+c))
                for b,c in product(V,repeat=2):
                    star=sum(arm(u,v) for u,v in product(V,repeat=2) if b==u or c==v)
                    assert pop(star)==5 and pop(avoid)==5 and pop(star&~avoid)<=3
                    count+=1
    print('star extensions',count)
def check_pair():
    # For every viable pair of link matrices and all marked independent
    # sets, check the quadratic 16*(5-M) >= 5*(3K-5)_+^2 identically.
    from fractions import Fraction as F
    used=Counter()
    for s in range(4):
        for a,b in product(range(64),repeat=2):
            da,db=size(a),size(b)
            if a not in inner(s&1,da) or b not in inner(s>>1,db):continue
            for x in Z:
                if not compatible(s&1,s>>1,a,x) or not reverse(s&1,s>>1,b,x):continue
                d=pop(x)
                masksA=[m for m in range(8) if a&shadow(1,m)==0]
                masksB=[m for m in range(8) if b&shadow(1,m)==0]
                for u,v in product(masksA,masksB):
                    if any(x&arm(i,j) for i,j in product(V,repeat=2) if u>>i&1 and v>>j&1):continue
                    used[da,db,d,pop(u),pop(v)]+=1
    for h,j,k,u,v in used:
        # weight t on the second layer.
        if max(u,v)<=1:continue
        a=3*u-5;b=3*(v-u)
        lo,hi=0,1
        if b>0:lo=max(lo,F(-a,b))
        if b<0:hi=min(hi,F(-a,b))
        c0=16*(5-h)-5*a*a
        c1=32*(h-k)-10*a*b
        c2=16*(2*k-h-j)-5*b*b
        test=[lo,hi]
        if c2>0 and lo<=F(-c1,2*c2)<=hi:test.append(F(-c1,2*c2))
        assert all(c0+c1*t+c2*t*t>=0 for t in test)
    print('independent two-layer choices',sum(used.values()),'distinct parameters',len(used))
if __name__=='__main__':rows();check_pair()
