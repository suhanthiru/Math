"""Square class and column-energy tests beyond the two-hub sieve."""
from math import isqrt,prod
from pathlib import Path
from collections import Counter
import sys
D=[1,45]
for i in range(2,45):D.append(45*D[-1]-16*D[-2])
def cross(x):
    m=abs(x)
    return (-4)**(m-1)*(-1)**(m*(m+1)//2)*(-1 if x<0 else 1)
def readrow(s):
    a=list(map(int,s.split()))
    e=a[0];q=1;r=[]
    for i in range(3):
        v=tuple(a[q+1:q+1+a[q]])
        assert all(abs(x)>=(2 if i<2 else 1) and (x>0 or x%2==0) for x in v)
        assert len(v)==a[q]
        q+=1+len(v);r.append(v)
    assert q==len(a) and -6<=e<=3
    u,v,w=r
    shift=lambda l:sum(1 if x>0 else -1 for x in l if x%2==0)
    j=shift(v)-shift(u);t=sum(x%2 for x in w)
    assert e+shift(u)+shift(v)+shift(w)==0 and abs(j)<=t and (j+t)%2==0
    assert 2*min(len(u),len(v))+len(w)+abs(e)>=4
    return e,u,v,w
def sqclass(e,u,v,w):
    s=2+sum(map(abs,u+v+w))
    assert s<=45
    p=prod(D[abs(m)] for m in u+v+w)
    m=lambda r:sum(32*(D[abs(i)-1]+cross(i))*(p//D[abs(i)]) for i in r)
    a=45*p-sum(16*D[abs(i)-1]*(p//D[abs(i)]) for i in w)
    b=4*e*p-sum(16*cross(i)*(p//D[abs(i)]) for i in w)
    y=(a-m(u))*(a-m(v))-b*b
    assert y%p==0
    y=y//p*45**(s%2)
    if y<0:return
    for q in range(1+(s<=41)):
        if isqrt(y)**2==y:yield q
        y*=37*53
def energy(e,u,v,w,s=45):
    for h,k in [(u,v),(v,u)]:
        n=2*len(h)+len(w)
        d=n+e*e
        f=-2*(h.count(2)-h.count(-2)+e*w.count(1))
        mx=4*(s-2)-3*n+(n+abs(e))**2+(2*len(k)+len(w))**2
        if 45*d+4*f>mx:return False
    return True
def stats(src,live=False):
    c=Counter();p=Counter();z=Counter();seen=set()
    with open(src,encoding='ascii') as f:
        for line in f:
            if live and not line.endswith('\n'):break
            x=readrow(line)
            assert x not in seen;seen.add(x)
            e,u,v,w=x
            c['total']+=1
            for j in sqclass(*x):
                c['square'+str(j)]+=1
                most=max(len(u),len(v))*2+len(w)+abs(e)
                z[most]+=1
                if not energy(*x):continue
                c['energy']+=1
                p[(e,u==v,w)]+=1
                if c['energy']<=15:print(j,x)
    print(c,z)
    print('distinct',len(p),p.most_common(22))
if __name__=='__main__':stats('twocore.open','--live' in sys.argv)
