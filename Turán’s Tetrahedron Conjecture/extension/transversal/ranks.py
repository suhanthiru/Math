"""Rational upper sums for the two internal classes. No floating point."""
from fractions import Fraction as F
from math import ceil
p=F(93,500)
ranges=[(0,30),(30,46),(46,48),(48,50),(50,52),(52,54)]
def row(a,b,N=200,J=50):
    l,h=F(a,100),F(b,100)
    k=F(1) if b<=46 else F(4,5)
    payment=0 if k==1 else (1-k)*p/l**3
    top=3*N if k==1 else ceil(N/l)
    U=F(top,N)
    start=(1-k)/h
    dv=(U-start)/J
    candidates=[(F(1),0)]
    for i in range(N,top):
        L,H=F(i,N),F(i+1,N)
        w=max(1-l*L,(1+h*H)/2)
        A=2-max(0,1-h*(F(2,3)+p*H**3))/w
        candidates.append((H,k*max(0,L*L-A)))
    if k==1:candidates.append((U,U*U-2))
    def envelope(v):
        return max(0,max(max(0,y-v)**2-c for y,c in candidates))
    upper=sum((1 if j in (0,J) else 2)*envelope(start+j*dv) for j in range(J+1))
    val=payment+dv*upper/(2*k*k)
    assert val<F(2,3)-F(1,100),(a,b,val)
    return ceil(val*10**6)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    assert F(54,100)**2-F(2,3)*F(54,100)**3>p and p*3==F(279,500)
    for a,b in ranges:print(a,b,row(a,b),'millionths',flush=True)
