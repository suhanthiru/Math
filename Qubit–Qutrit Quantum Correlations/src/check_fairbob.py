"""Independent exact algebra for the two commutator tests in fairbob.tex.
No sampling. We work with t arbitrary, complex b entries with zero sum,
and d of modulus one, parameterized rationally.
"""
from sympy import Matrix, I, Rational, symbols, sqrt, simplify, factor, eye
from check_covariance import need
def zero(name,x):
    y=factor(x)
    need(y==0,(name,y))
    print(name,'OK')
def run():
    t,a,x,y,X,Y,l,q,r=symbols('t a x y X Y l q r',real=True)
    d=(1+I*a)/(1-I*a)
    d1=d.conjugate()
    b=[x+I*X,y+I*Y,-x-y-I*(X+Y)]
    f=[-1,t,1]
    h=Matrix([3-2*t-t*t,4*t,-3-2*t+t*t])/(3+t*t)
    s=[h[(i+1)%3]-h[(i+2)%3] for i in range(3)]
    j=[s[i]**2-2+2*s[i] for i in range(3)]
    n=[s[i]**2-1-s[i] for i in range(3)]
    v=Matrix([(t-1)*b[0],2*b[1],(-1-t)*b[2]])
    u2=27*(1-t*t)**2/(3+t*t)**3
    w=h.dot(v)
    e=2*t*b[0]+(3+t)*b[1]
    sq=lambda z:z*z.conjugate()
    zero('h sum',sum(h))
    zero('h norm',h.dot(h)-2)
    zero('w',w-sum(i*k for i,k in zip(f,b)))
    zero('shape mean',sum(j))
    zero('shape norm',sum(y*y for y in j)-54+48*u2)
    zero('persistence',2*sum(sq(x) for x in v)-sq(w)-sq(e))
    zero('variance',2*(3+t*t)*sum(sq(x) for x in b)-3*sq(w)-sq(e))
    zero('mixed',sum(x*y for x,y in zip(b,n))-18*(1-t*t)*e/(3+t*t)**2)
    B=Matrix.diag(q,r,1-q-r)+0*I*eye(3)
    D=0*eye(3)
    D=Matrix(D);B=Matrix(B)
    F=l*Matrix.diag(-1,t,1)
    Z=Matrix.zeros(3,3)
    for i in range(3):
        u=(i+1)%3;k=(i+2)%3
        B[u,k]=b[i];B[k,u]=b[i].conjugate()
        D[u,k]=d;D[k,u]=d1
        Z[u,k]=d*h[i]/2;Z[k,u]=-d1*h[i]/2
    def prod(A,B):
        return (A.H*B).trace()
    def real(z):return (z+z.conjugate())/2
    zero('uniform expectation',(B*D).trace())
    zero('uniform variance',(B*D*D).trace()-2)
    zero('commutator covariance',prod(B*F-F*B,Z)-real((B*D*F).trace()))
    zero('norm',prod(Z,Z)-1)
    left=12*(B*Z.H*Z).trace()-2*prod(B*D-D*B,Z)
    right=4+q*j[0]+r*j[1]+(1-q-r)*j[2]+2*real(d**2*sum(x*y for x,y in zip(b,n)))
    zero('resolvent expansion',left-right)
    m=Rational(2,5)
    rad=Rational(4,5)
    need(2*m+sqrt(2*(1-m*m))<Rational(21,10),'projection')
    need(6*rad**2+2*rad*Rational(21,10)==Rational(36,5),'first')
    need(4+6*sqrt(m**2+(1-m*m)*(1-rad**2)/(1+2*rad**2))<Rational(29,4),'second')
    need(Rational(8,37)-Rational(43,200)==Rational(9,7400),'margin')
    print('scalar endpoints OK')
if __name__=='__main__':run()
