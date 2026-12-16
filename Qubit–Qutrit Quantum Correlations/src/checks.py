"""Interval computations with Arb on exact analytic models. Natural logarithms."""
from flint import arb as R,ctx
from control5 import H,certificate

def check(x,msg):
    if not x:raise ArithmeticError(msg)
def h(t):
    return H([(1+t)/2,(1-t)/2])
def bounds(x,lo,hi,den):
    check(R(lo)/den<x and x<R(hi)/den,'interval failed')
def plane(a,t):
    r=R(2).sqrt()*a
    g=(R(2)/3).sqrt()*t
    k=(2*a*a+4*t*t/3).sqrt()
    spectrum=[(1+i*g+j*k)/4 for i in (-1,1) for j in (-1,1)]
    check(all(x>0 for x in spectrum),'positivity on the support')
    quant=h(r)+R(2).log()-H(spectrum)
    mi=h(a)-(h(a+t)+h(a-t))/2
    f=lambda x,z:h(x)+h(z)-h((x*x+z*z).sqrt())
    deficit=(f(a-t/3,a+t)+f(a+t/3,a-t))/2-f(a,a)
    G=quant-2*mi
    print('support spectrum:',spectrum)
    print('I(A:B), measured MI, G, two oriented estimates',quant,mi,G,deficit)
    return G,deficit

def transverse():
    # Z diagonal blocks in the basis q0,(q1+q2)/sqrt(2),(q1-q2)/sqrt(2).
    P=[R(j)/40 for j in (12,6,3)]
    T=[R(j)/40 for j in (4,10,5)]
    lm=lambda x,y:(x-y)/(x.log()-y.log())
    W=[[lm(x,y) for y in T] for x in P]
    z=[W[i][i] for i in range(3)]
    # F1=diag_R(3,-2,-2), F2=diag_R(0,1,-1). Real scalar w couples only to F1.
    F=[-R(1)/3,R(4)/3,-R(2)]
    u=R(99)/100
    A=u*lm(sum(P),sum(T))-sum(z)
    B=-sum(x*y for x,y in zip(F,z))
    C=3*u-sum(x*x*y for x,y in zip(F,z))-R(50)/9*(W[0][1]+W[1][0])
    D=3*u/10-R(2)/3*(W[0][2]+W[2][0])-R(1)/3*(W[1][2]+W[2][1])
    check(A>R(18)/1000 and C>0 and D>R(11)/1000 and A*C-B*B>R(9)/10**6,'transverse bound')
    print('transverse test at 99/100: A,B,C,D,AC-B^2',A,B,C,D,A*C-B*B)

def entangled():
    # Plane X-state in the exchange coordinates. Coefficients r,s,g,c,k.
    r=R(2)/5;g=R(4)/25;c=R(6)/25;k=-R(3)/5
    a=1/R(2).sqrt();b=1/R(3).sqrt();v=(R(2)/3).sqrt()
    eig=lambda y:[(1+s*g+i*(r*r+(c-s*y)**2).sqrt())/4 for s in (1,-1) for i in (1,-1)]
    w=eig(k)
    check(all(x>0 for x in w) and any(x<0 for x in eig(-k)),'entanglement test')
    x=r*a
    f=lambda y:h(x)-(h(x+y)+h(x-y))/2
    q=f(a*(b*g+v*c))
    lost=f(a*(b*g-v*c))
    ca=h(r)-sum(h(((r+i*b*g)**2+v*v*c*c).sqrt()) for i in (1,-1))/2
    cb=R(2).log()-sum((1+i*x)*h(a*(g*g+c*c).sqrt()/(1+i*x)) for i in (1,-1))/2
    G=h(r)+R(2).log()-H(w)-2*q
    bound=ca+cb-lost-2*q
    print('entangled plane: gap, crossed bound, Bob information loss',G,bound,cb-q)
    bounds(G,1930,1931,10000)
    bounds(bound,-4354,-4353,10**8)
    bounds(cb-q,1742,1743,10**8)

def test(bits):
    ctx.prec=bits
    print('bits',bits)
    transverse()
    entangled()
    G,D=plane(R(1)/5,R(1)/5)
    bounds(G,1185,1186,10**6)
    bounds(D,-14287,-14286,10**9)
    G,_=plane(R(1)/2,R(1)/1000)
    bounds(G,1643,1644,10**10)
    G,D=plane(R(1)/5,R(1)/10000)
    bounds(G,6001,6002,10**14)
    bounds(D,-1031,-1030,10**14)
    print('ZQ (39)')
    value=-R(2)/9*(R(9)/8).log()-R(7)/9*(R(63)/64).log()
    print(value)
    bounds(value,-13926,-13925,10**6)
    print('2x4 control')
    g=h(1/R(2).sqrt())-2*h(R(1)/2)+R(2).log()
    bounds(g,-15028,-15027,10**6)
    print(g)
    g=h(1/R(2).sqrt())-2*h(R(1)/2)+6*h(R(1)/6)/5
    print('equal prior lower bound',g)
    bounds(g,10685716065,10685716066,10**11)
    certificate(bits)
    # Exact full-rank version with white noise. Six zero eigenvalues gain noise/10.
    e=R(1)/100000
    a=(5-R(5).sqrt())/10;b=(1-a*a).sqrt()
    r=R(3)/5;g=R(3)/40;c=R(9)/20
    ev=[(1-e)*j/160+e/10 for j in (73,67,13,7)]+[e/10]*6
    qb=h((1-e)*r)+H([(1-e)/2+e/5]*2+[e/5]*3)-H(ev)
    u=(1+R(5))/4
    split=[(1,R(1)/2),(1,R(1)/2),(-1,1/(1+2*u*u)),(-1,u*u/(1+2*u*u)),(-1,u*u/(1+2*u*u))]
    pq=[[(1-e)*k*(1+i*(r+j*(g*a+c*b))/R(2).sqrt())/4+e/10 for j,k in split] for i in (-1,1)]
    iq=H([sum(p) for p in pq])+H([sum(p) for p in zip(*pq)])-H(pq[0]+pq[1])
    print('independent full-rank 2x5 control',qb,iq,qb-2*iq)
    bounds(qb-2*iq,-692,-691,10**6)
    print('VERIFIED')
if __name__=='__main__':
    for precision in (192,256):test(precision)
