"""Rational Bernstein certificates for all support planes and the Pearson test.
Each terminal rectangle is certified by polynomial signs. No numerical inputs.
"""
from math import comb,lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import numpy as np

Poly,x,y=ring("x,y",QQ)
def basic(s):
    return s if hasattr(s,'to_dict') else Poly(s)
def bern(s):
    """Return the tensor Bernstein coefficients on [0,1]^2 up to a common positive factor."""
    s=basic(s)
    if not s:return np.array([[0]],dtype=object)
    p=int(s.degree(x));q=int(s.degree(y))
    A=np.zeros((p+1,q+1),dtype=object)
    d=lcm(*(int(v.denominator) for v in s.values()))
    for ij,v in s.items():A[ij]=int(v*d)
    def comp(m):
        b=lcm(*(comb(m,j) for j in range(m+1)))
        return np.array([[comb(i,j)*(b//comb(m,j)) for j in range(m+1)]
                    for i in range(m+1)],dtype=object)
    return comp(p)@A@comp(q).T

def halves(a,j):
    if j==1:
        l,r=halves(a.T,0)
        return l.T,r.T
    L=np.empty_like(a);R=np.empty_like(a)
    k=len(a)-1
    for i in range(k+1):
        L[i]=a[0]*(1<<(k-i))
        R[k-i]=a[-1]*(1<<(k-i))
        if i<k:a=a[:-1]+a[1:]
    return L,R

def signs(polys,test,width=1.,limit=32):
    n=depth=0
    def rec(A,w,h,d,x0,y0):
        nonlocal n,depth
        if test(lambda k: A[k].min()>0):
            n+=1;depth=max(depth,d);return
        if d>=limit:
            raise ArithmeticError((x0,y0,w,h,[k for k,a in A.items() if a.min()<=0]))
        j=int(h>w*width)
        K={k:halves(a,j) for k,a in A.items()}
        w=w if j else w*.5;h=h*.5 if j else h
        for i in range(2):
            rec({k:v[i] for k,v in K.items()},w,h,d+1,x0+(1-j)*i*w,y0+j*i*h)
    rec({k:bern(a) for k,a in polys.items()},1.,1.,0,0.,0.)
    return n,depth

def proof(large,pearson=False):
    D=QQ(9,64)+(QQ(55,64)*x) if large else QQ(9,64)*x
    R=y;t=1-D;m=1-R;s=1-t*m
    u=QQ(0) if large else QQ(1,25)
    g=QQ(43,200) if large else QQ(27,125)
    C=Poly(QQ(1,3)) if large else sum(s**i*QQ(1,2*i+3) for i in range(6))
    b=1+m*(u+C*D)
    E=b+C*R*(1+m*u)
    H=E-g*b
    J=C*R*(1+m*u)-g*b
    K=C*(1+u*m*R)-g*b
    L=C*D+u*m*(C*D*R**2+m*(1+C*R))-g*(b*D*R+m**2*(C*D+u))
    T=1+C*s+u
    N,rem=divmod(H*(T-1)-T*L,R)
    assert not rem
    det=C*R*u-g*(u+C*D)
    assert J*L-D*R*K*K==m*m*H*det
    h=Poly(QQ(1,8)) if pearson else (4+t*m)*QQ(1,128)
    q=QQ(0) if pearson or not large else QQ(49,576)
    W=H*t*m*h
    A=J*t+8*W
    B2=D*R*K*K*t
    P=L-W
    det2=m*det+h*(8*L-t*J)-8*h*h*t*m*H
    assert A*P-B2==H*t*m*det2
    F=A+P*q
    G=J*t+8*L
    out=dict(q=F,low=F**2-4*q*B2,up=G,high=G**2-32*B2,a=A,cross=A*A-8*B2,
            l=-P,big=B2-8*P**2,interior=det2,good=det,pos=J)
    out.update(incr=P,small=q*P**2-B2)
    def test(ok):
        if (ok("good") and ok("pos")) or (ok("interior") and ok("incr")):return True
        if not(ok('q') and ok('up') and ok('high') and ok('low')):return False
        return ((ok('a') and ok('cross')) or ok('interior') or ok('l')
                or ok('big') or (q and ok('incr') and ok('small')))
    root=signs(dict(slope=N),lambda k:k('slope'))
    return root,signs(out,test,width=1.15 if large else .7)

def sym():
    P=(2-x)*(QQ(1,10)+sum(x**i*QQ(1,2*i+1) for i in range(17)))-2
    return signs(dict(P=P),lambda k:k('P'),width=1.e12)
if __name__=='__main__':
    print('symmetric curvature',sym(),flush=True)
    for large,pearson in [(False,False),(True,False),(True,True)]:
        print('large',large,'Pearson',pearson,'slope, chord',proof(large,pearson),flush=True)
