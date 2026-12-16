"""Polynomial check of the uniform Q Fisher bound. All coefficients
are exact. This path uses symbolic block assembly and characteristic
polynomials over ZZ, with no certificate file.
"""
import sympy as sp
from math import comb
t=sp.symbols('t', real=True)
v=sp.Matrix
def need(ok,info):
    if not ok:raise ArithmeticError(info)
def build():
    A=v([[0,1,-1],[-1,0,1],[1,-1,0]])
    B=sp.ones(3)-sp.eye(3)
    f=v([-1,t,1])
    delta=A*f
    T=t*t+3
    tau=1+3*t*t
    h=v([3-2*t-t*t,4*t,-3-2*t+t*t]) # all h,s scaled by T
    s=A*h
    L=v([2*T*T+y*y+2*T*y for y in s])
    # Matrix numerators of P,R, with common multiplier 3*T.
    P=3*sp.diag(*h)*B
    ell=v([6*d-d*d for d in delta])-t*h
    R=sp.zeros(3)
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3
        R[i,j]=-3*h[k]+ell[k]*delta[j]
        R[j,i]=-3*h[k]-ell[k]*delta[i]
    G=6*sp.diag(*L)+2*T*(A.T*P+P.T*A)-P.T*P
    N=2*T*(A.T*R-P.T*A)-P.T*R+6*tau*T*B
    H=6*sp.diag(*(12*T*T-L[i] for i in range(3)))-2*T*(A.T*R+R.T*A)-R.T*R
    Z=6*tau*T*B
    for sign,W in [(1,H+Z),(-1,H-Z+8*T*T*A.T*A)]:
        J=sp.BlockMatrix([[G,N],[N.T,W]]).as_explicit().applyfunc(sp.expand)
        need(J==J.T and J*v([1,1,1,0,0,0])==sp.zeros(6,1),'null space')
        yield sign,J
    return

def signs():
    for sign,J in build():
        # Check all elementary symmetric functions. They are even in t.
        cc=(-J).charpoly().all_coeffs()[1:]
        need(cc[5]==0,'singular')
        for i,k in enumerate(cc[:5],1):
            g=sp.Poly(k,t,domain='ZZ')
            n=g.degree()//2
            need(all(g.nth(m)==0 for m in range(1,g.degree()+1,2)),'parity')
            # Use the substitution t^2=y/(1+y). The t=1 value follows by continuity.
            def coeff(j):return sum(g.nth(2*h)*comb(n-h,j-h) for h in range(j+1))
            test=[coeff(j) for j in range(n+1)]
            need(test[0]>0 and min(test)>=0,(sign,i,test))
            print(sign,'order',i,'degree in t^2',n,'# positive',sum(1 for s in test if s>0))
def compare():
    # Independent direct identity in the 9 entries of S, two components
    # of d, and amplitude z. Check at nine t values. Both sides have
    # degree at most eight in t after multiplication by 6*T^2.
    a,b,c,u,vv,w,j,k,l,r,i,z=sp.symbols('a b c u v w j k l r i z',real=True)
    e=sp.I
    d=r+e*i
    o=sp.Matrix([u+e*j,vv+e*k,w+e*l])
    aa=sp.Matrix([a,b,c])
    def cyc(x):
        return sp.Matrix([[0,x[2],x[1].conjugate()],[x[2].conjugate(),0,x[0]],[x[1],x[0].conjugate(),0]])
    S=sp.diag(*aa)+cyc(o)
    D=cyc([d]*3)
    beta=S*S
    bsum=beta[1,2]+beta[2,0]+beta[0,1]
    def sq(y):return (y.H*y).trace()
    def real(x):return (x+x.conjugate())/2
    X=list(build())
    du=d*aa;dv=d.conjugate()*o.conjugate()
    er=d*o.conjugate()
    for m in range(9):
        f=sp.Matrix([-1,m,1])
        F=z*sp.diag(*f)
        T=m*m+3
        h=sp.Matrix([3-2*m-m*m,4*m,-3-2*m+m*m])/T
        A=sp.Matrix([[0,1,-1],[-1,0,1],[1,-1,0]])
        B=sp.ones(3)-sp.eye(3)
        delta=A*f;s=A*h
        L=sp.diag(*[2+x*x+2*x for x in s])
        tau=sp.Rational(1+3*m*m,T)
        c0=f[0]-h[0]*delta[0]
        left=(r*r+i*i)*(beta*L).trace()+sq(S*(D+F)-(D+F)*S)/3-2*real((beta*D*F).trace())
        # Adjustments used when the Q law is uniform.
        left+=2*real(tau*d*d*bsum)
        # Signed correction from sum_i (h_i delta_i - f_i)=constant per term.
        left+=2*z*(sum(f)-c0)*real(d.conjugate()*bsum)
        h1=(6*delta-delta.multiply_elementwise(delta)-m*h*T)/(3*T)
        R=sp.zeros(3)
        for q in range(3):
            a1=(q+1)%3;a2=(q+2)%3
            R[q,a1]=-h[a2]+h1[a2]*delta[a1]
            R[a1,q]=-h[a2]-h1[a2]*delta[q]
        P=sp.diag(*h)*B
        arg=A*(du-dv)-z*sp.diag(*delta)*o-sp.Rational(3,2)*(P*du+R*dv)
        M,N=[J.subs(t,m) for sign,J in X]
        W=M[:3,:3];B0=M[:3,3:]
        rhs=sq(arg)*4*T*T+(du.H*W*du)[0]+2*real((du.H*B0*dv)[0])
        r0=er.applyfunc(sp.re);i0=er.applyfunc(sp.im)
        rhs+=(r0.T*M[3:,3:]*r0)[0]+(i0.T*N[3:,3:]*i0)[0]
        # The norm squared of the real and imaginary pieces of a
        # complex vector against a real quadratic form is phase invariant.
        diff=sp.expand(6*T*T*left-rhs)
        need(diff==0,('expansion',m,diff))
    print('9 polynomial tests in 12 real variables OK')
if __name__=='__main__':signs();compare()
