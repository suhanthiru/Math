"""The qutrit commutator test. Exact rational identities, then stress tests.

The indeterminate w stands for a phase and w**(-1) for its conjugate.
"""
import sympy as s
import numpy as np

def rational():
    t,w=s.symbols('t w')
    m=1-t+t*t
    nu=t*(1+t)/(2*m)
    def circ(x,y):return s.Matrix([[0,x,y],[y,0,x],[x,y,0]])
    D=circ(w/3,1/(3*w))
    A,B,C=t*(2-t),t*t-1,2*t-1
    J=s.Matrix([[0,A,C],[-A,0,B],[-C,-B,0]])/(6*m)
    F=s.diag(0,t,1)
    q=s.ones(3,1)/s.sqrt(3)
    v=J*q
    r=q/s.sqrt(3)+2*s.sqrt(3)*v
    U=3*D.multiply_elementwise(J)
    M=-12*U*U-2*(D*U-U*D)
    M0=r*r.T+q*q.T/3
    shift=F-nu*s.eye(3)
    def zero(P):
        for x in P:
            assert s.cancel(x)==0,x
    zero(J-v*q.T+q*v.T)
    zero(v.T*v-s.eye(1)/18)
    zero(r.T*r-s.eye(1))
    zero(2*(F*U-U*F)-D*shift-shift*D)
    zero(M-M0.multiply_elementwise(s.eye(3)+circ(1/w**2,w**2)))
    zero(D*D-(2*s.eye(3)+circ(1/w**2,w**2))/9)
    M=s.simplify(M)
    z=s.symbols('z',real=True)
    b=M-z*D**2
    assert s.cancel(s.trace(b)-(4-2*z)/9*3)==0
    assert s.cancel(s.trace(b*b)-s.trace(b)**2/3-2*((z-1)**2+9)/27)==0
    k=s.Rational(40,11)
    for mu,extra in [(s.Rational(4,9),0),(s.Rational(3,8),1)]:
        y=mu-s.Rational(1,3)
        target=(2*k-4)/9-extra*2*k*y/3
        margin=target**2-2*((k-1)**2+9)*y/27
        assert margin>0 and target>0
        print('purity',mu,'squared margin',margin)
    print('all rational and Laurent polynomial identities passed')
    
def adj(H):return H.conj().T
def rand(rng):return rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))
def stress():
    rng=np.random.default_rng(2497719)
    n=5000
    worst=0.
    count=0
    for i in range(n):
        N=rand(rng)
        U=np.linalg.qr(N)[0]
        rank=2 if i%7==0 else 3
        val=rng.exponential(size=rank)
        if i%11==0:val[:]=1
        val/=sum(val)
        B=(U[:,:rank]*val)@adj(U[:,:rank])
        X=rand(rng)[:rank,:rank]
        X=X+adj(X)
        X-=np.trace(X)/rank*np.eye(rank)
        H=U[:,:rank]@X@adj(U[:,:rank])
        prob=np.diag(B).real
        scores=np.diag(H).real/prob
        order=np.argsort(scores)
        B=B[np.ix_(order,order)]
        H=H[np.ix_(order,order)]
        prob=prob[order]
        F=scores[order]
        t=(F[1]-F[0])/(F[2]-F[0])
        m=1-t+t*t
        nu=F[0]+(F[2]-F[0])*t*(1+t)/(2*m)
        w=np.exp(2j*np.pi*rng.random()) if i%2 else 1.
        D=(np.roll(np.eye(3),1,axis=1)*w+np.roll(np.eye(3),2,axis=1)*w.conjugate())/3
        r0=np.array([t*(2-t),t*t-1,2*t-1])/(6*m)
        J=np.zeros((3,3))
        J[0,1],J[1,2],J[0,2]=r0
        J=3*D*(J-J.T)
        M=12*adj(J)@J-2*(D@J-J@D)
        d=np.trace(B@D).real
        R=np.trace(B@D@D).real-d*d+np.trace(B@M).real
        a=np.trace(H@D).real-d*(nu-prob@F)
        def div(x,y):
            return (np.log(x)-np.log(y))/(x-y) if x!=y else 1/x
        K=sum(abs(X[j,k])**2*div(x,y) for j,x in enumerate(val)
              for k,y in enumerate(val))
        assert R>-1.e-12
        slack=(K-(prob@F**2))*max(0.,R)-a*a
        worst=min(worst,slack/max(K*R,1.e-12))
        if i%2==0:
            smax=max(val)
            assert R<=2/9+smax+np.trace(B@D).real/3+1/9+abs(d)/3+1.e-11
        if d*nu<=0 and val@val<=3/8:
            assert R<=(1+40/11)*(np.trace(B@D@D).real-d*d)+1.e-11
            count+=1
    print(n,'random tangents, including rank two and flat spectra')
    print('most negative relative residual',worst,'low-purity sign tests',count)
    assert worst>-5.e-9 and count>0

if __name__=='__main__':
    rational()
    stress()
