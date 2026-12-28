"""Exact rational calculation for the projection and determinant refinement."""
from sector_three import Q,data,values
HALF=Q(1,2)
H=Q(411464581,10**11)
TSTAR=Q(497912484228,10**12)
EPS=Q(52525,10**7)

def floors(h=H,r=Q(73,100)):
    th=h/(1+h)
    a=(1+r*r)*th/2
    b=2*th
    s=HALF+4*a
    assert 0<2*a<b<HALF and s<2 and HALF+a-b>0
    # A line supporting the concave parabola from below on [b,1/2].
    f=lambda x:(1-x)*(x-a)
    line=lambda x:(HALF-a)*x+(HALF-x)*(b-2*a)
    assert f(b)==line(b) and f(HALF)==line(HALF)
    small=a*4*line(s/4)
    large=a*(f(HALF)+3*f(b))
    assert large>=small>Q(8088012,10**10)
    return th,a,b,s,small,large

def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    u=floors()
    print('projection, local eigenvalue, local tail, total tail, two determinant bounds')
    print([float(x) for x in u])
    A,z=data(Q(1,75000))
    y=values(HALF,A,z)
    print('q floor contradiction margin',float(y[3]+H+y[5]*u[4]))
    assert y[3]+H+y[5]*u[4]>Q(39,10**13)
    x=values(TSTAR,A,z)
    d=[p-EPS*q for p,q in zip(x,y)]
    print('after subtraction [A,B,C,g,h4,D]',[float(v) for v in d])
    assert min(d)>0 and d[5]==d[1]/16+d[2]/32
    print('t',TSTAR,'g-EPS*H',float(d[3]-EPS*H))
    assert d[3]-EPS*H>Q(16,10**13)
    # Check the scalar identity directly in all five eigenvalue sectors.
    for j in range(5):
        assert (1-3*TSTAR)**j-EPS*(-HALF)**j==sum(v*r[j] for v,r in zip(d,A))+d[4]*(j==4)
    print('q/p >',-H,'minimum in the frame gauge >',-H/2)
    print('PROJECTION FLOOR PASS')
if __name__=='__main__':check()
