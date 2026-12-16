"""Exact grid check of the qubit lift, no dependencies, no floats.
Samples on each rational box are converted to Bernstein coefficients
by inversion of small binomial matrices. This also brackets the sharp
universal transverse-bias threshold using positive power series.
"""
from fractions import Fraction as R
from math import comb
from itertools import product

def need(x,what):
    if not x:raise ArithmeticError(what)

def transform(n):
    x=[R(i,n) for i in range(n+1)]
    rows=[[comb(n,k)*t**k*(1-t)**(n-k) for k in range(n+1)]
          +[R(i==k) for k in range(n+1)] for i,t in enumerate(x)]
    for j in range(n+1):
        rows[j]=[z/rows[j][j] for z in rows[j]]
        for i in range(n+1):
            if i==j:continue
            rows[i]=[u-rows[i][j]*w for u,w in zip(rows[i],rows[j])]
    return [r[n+1:] for r in rows]

def lift(t,v,G):
    # Numerator of the tangent estimate divided by v, using
    # cancellation with R before expansion at v=0.
    d=1-t;A=d*(1-G)*((2-t)*G-1)
    B=d*(3*G-1-(4-t)*G**2)+t*G*(1-G)
    C=1+t*G-2*G**2;E=1-t*G**2
    n=t*G*(1-G)+v*E
    return (1+v)*(A+v*(B+v*(C+v*E)))+R(3,10)*G*(2*d+(2-t)*v)*(d-v**2)*n

def g(t,k=100):
    # positive coefficients sum to one
    p=sum(2*t**i/((2*i+1)*(2*i+3)) for i in range(k))
    dp=sum(2*i*t**(i-1)/((2*i+1)*(2*i+3)) for i in range(1,k))
    return p,dp,p+t**k/(2*k+1)

def certificate():
    tlist=[R(0),R(3,8),R(5,8),R(4,5),R(9,10),R(15,16)]
    hlist=[R(j,1000) for j in [667,727,786,847,899,925]]
    vlist=[R(0),R(1,5),R(2,5),R(1)]
    ns=[6,3,4]
    bases=[transform(n) for n in ns]
    indices=list(product(*(range(n+1) for n in ns)))
    for q in range(5):
        a,b=tlist[q:q+2];u,w=hlist[q:q+2]
        m=(a+b)/2
        p,dp,_=g(m)
        for x,y in [(a,u),(b,w)]:
            need(g(x)[2]<y,'chord above')
            need(p+(x-m)*dp>y-R(1,200),'truncated tangent below')
        mins=[]
        for l,r in zip(vlist,vlist[1:]):
            z={}
            for i,j,k in indices:
                x=a+(b-a)*i/6
                G=u+(w-u)*i/6-R(j,600)
                v=l+(r-l)*k/4
                z[(i,j,k)]=lift(x,v,G)
            for i,B in enumerate(bases):
                z={key:sum(c*z[key[:i]+(j,)+key[i+1:]] for j,c in enumerate(B[key[i]])) for key in indices}
            h=min(z.values())
            need(h>0,('Bernstein sign',q,l))
            mins.append(10**6*h//1)
        print('row',q,'minima times 1e6 floored',mins)
    need(sum(tlist[-1]**i/(2*i+3) for i in range(100))>R(6,5),'tail range')
    print('all',15*len(indices),'coefficients positive')

def T(s,n=85):
    v=sum(s**k/(2*k+1) for k in range(n))
    return v,v+s**n/((1-s)*(2*n+1))

def threshold():
    # Sign of d(t+2/T(t)-2)/dt, after clearing t*T^2
    a,b=R('0.526884245702121'),R('0.526884245702123')
    x,X=T(a);y,Y=T(b)
    need(a*x*x+x>1/(1-a) and b*Y*Y+Y<1/(1-b),'critical root')
    lo=a+2/Y-2;hi=b+2/x-2
    u,v=R('0.3239828951032'),R('0.3239828951033')
    need(u*u<lo<hi<v*v,'transverse threshold')
    print('t in',a,b,'critical |y| in',u,v)
    need(sum(((R(2,3)+R(1,10))**i-R(2,3)**i)/(2*i+1) for i in range(1,9))>R(1,10),'large radius')

if __name__=='__main__':
    certificate()
    threshold()
