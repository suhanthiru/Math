"""Strict comparisons in the proof for arbitrary oriented pairs. Pure Python."""
from fractions import Fraction as F
from pathlib import Path
from certify import check
if not __debug__:raise RuntimeError('Use asserts')
m=F(1,3)
four=F('.0041')
G=F('.030')
S=F('.363')
C=F('.003')
w=F('.04')
l=F('.16')
def below(a,b):
    global tests
    assert a<b,(a,b)
    tests+=1
def main():
    global tests
    tests=0
    s0,q0,t0=[check(Path('small-all-'+k+'.json')) for k in ['r','x0,0,1','x0.5,21,22']]
    s=F('.35865')
    q=F('.0002175')
    eps=F(2,10**6)
    below(s0+90*eps,s);below(q0+4*eps,q)
    below(t0+81*eps+F(1,84),G)
    below(G,(m-l)**2)
    below(G,(F('.507')-m)**2)
    below(3/l,22)
    below(3*q/l,four)
    below(s+four,S)
    below((F('.84')*3/l-2)*q+eps,C)
    below(S,F('.603')**2)
    # If the mass u after the first two blocks is at least 1/3
    a=F('.36')
    below(C,a*(3*a-1)/9)
    below(C,F(2,9)-(1-a)*(a*a+F('.30')*F('.70')))
    below(C,F(2,9)-F('.30')*F('.70'))
    below(C,m*w*(1-F('.40')-m)-F(3,4)*(F('.40')-m)*F('.06')**2)
    # If u<1/3 and c<=u/2
    j=F('.147')
    below(S,(1-j)**2/2)
    below(C,j*j/2*(1-3*j/2)-F(3,4)*(m-j)**3)
    # If u<1/3 and c>=u/2
    k=F('.155')
    below(S,(1-k)**2/2+k*k/4)
    o=F('.160')
    below(C,(o-w)*w*(2-3*o)-F(3,4)*(m-o)**3)
    below(S,(1-o)**2/2+F('.101')**2)
    z=F('.054')
    below(C,z*(k-z)*(2-3*o)-F(3,4)*(m-k)**3)
    # Tail, considering 0,1,>=2 active large classes
    below(G,(m-w)**2)
    below(G,(m-3*w/2)**2*F(2,3)-w*w/2)
    below(G,(1-F('.603')-w)**2/4-w*w)
    below(G,(1-w)**2/6-3*w*w/2)
    # masses of the three blocks
    for x in [F('.19'),F('.474')]:below(S,x*x+(1-x)**2/2)
    # r_i= own missing mass, k=external present mass
    below(G,2*l*(F('.19')-l)+(F('.26')-l)*(2*m-F('.26')-l))
    below(2*F('.16'),2*m+F('.38'))
    k=F('.08')
    below(G,(F('.526')-m-k)**2+2*(F('.19')-k)*k)
    below(F('.526')-m,F('.263'))
    below(F('.19'),F('.526')-m)
    gain=F('.015')
    below(3*G/(2*k)+gain,3*F('.526')-1)
    below(3*G/(2*k)+gain,(3-F(9,20))*F(2,3)-1)
    below(3*G/(4*k)+gain+F(9,5)*max(m-F('.19'),F('.474')/2),1)
    assert F(3,5)*F(4,3)==F(3,4)+F(1,20)
    assert F(3,5)*6/2==F(9,5)
    assert F(3,5)*6/8==F(9,20)
    print('Strict rational comparisons passed',tests)
if __name__=='__main__':main()
