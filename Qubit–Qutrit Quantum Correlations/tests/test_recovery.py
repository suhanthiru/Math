"""Independent tests for recovery amplitudes, crossed remainders and tilts."""
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
from cqc import *
from controls import onplane,commuting,crossed
from markov import scores,verify as validate_markov,markov
from petz_cross import check as validate_petz
from check_field import verify as first_field
from check_field_independent import verify as second_field
from check_markov import test as arb_markov
from check_tracial import verify as rectangles
from tracial import find,gauge
from moment import eval_m
from dual_rate import adj,choices

def root(y):
    d,V=np.linalg.eigh(y)
    return (V*np.sqrt(d.clip(0)))@adj(V)
def lg(y):
    d,V=np.linalg.eigh(y)
    return (V*np.log(d.clip(1.e-30)))@adj(V)
def relative(x,y):return np.vdot(x,lg(x)-lg(y)).real

def test_recovery_channels():
    rng=np.random.default_rng(754663)
    for n,m,k in [(2,2,1),(2,3,2),(5,2,3),(4,4,6),(3,7,3),(3,1,4)]:
        for _ in range(15):
            W=np.linalg.qr(random_vec(rng,(m*k,n)))[0].reshape(k,m,n)
            a=gram(random_vec(rng,(n,n)));b=gram(random_vec(rng,(n,n)))
            def Phi(y):return sum(K@y@adj(K) for K in W)
            for classical in (False,True):
                E=lambda y:np.diag(y.diagonal()) if classical else y
                p=E(Phi(a));q=E(Phi(b));h=root(p)@np.linalg.inv(root(q))
                loss=relative(a,b)-relative(p,q)
                val=sum(np.linalg.norm(K@root(a)-h@K@root(b))**2 for K in W)
                count=m if classical else m*m
                assert val<=count*loss+2.e-11
                g=root(b)@sum(adj(K)@adj(h)@h@K for K in W)@root(b)
                assert np.sum(np.abs(np.linalg.eigvalsh(g-a)))**2<=4*val+1.e-12

def test_schatten_integral():
    rng=np.random.default_rng(96788)
    for n in [2,3,5]:
        y=gram(random_vec(rng,(2*n,2*n)))
        p=y.diagonal().real
        a=y*np.tile(np.eye(n),(2,2));b=y*np.kron(I2,np.ones((n,n)))
        A=root(root(a));B=root(root(b))
        def integrand(t):
            f=(A*p**(-(1+1j*t)/4))@B
            r=adj(f)@f
            return np.vdot(r,r).real*np.pi/(2*(np.cosh(np.pi*t)+1))
        T=quad(integrand,-15.,15.,epsabs=2.e-12)[0]
        l,_,G=markov(y)
        assert abs(T-np.exp(-l))<3.e-12
        assert np.trace(expm(G)).real<=T+1.e-14
        assert l<=S(a)+S(b)-H(p)-S(y)+1.e-13
    validate_markov();validate_petz()
    for t in [.2,.0001]:
        s=scores(onplane(.2,t),0.,'full',True)
        assert np.all(s[:,0]<0) and np.all(s[:,3]>0)

def test_scalar_fields():
    rng=np.random.default_rng(7153)
    b,z,v=rng.random((3,1000))
    b=.003+b*3;z*=.995;v*=(1-z)*.995
    k,L,h,j,J,e1,e2,x,r,s,err=gauge(b,z,v)
    assert max(err)<1.e-10
    assert np.all(k**2<=32*(h*h+(h*h-j*j)**2/(8*(h*h+j*j)))*L+1.e-12)
    assert min(L)>=-1.e-12
    for t in (0.,.16,.7,.95):
        h0=1.e-4
        Y,g,A,G=find(b,t*np.ones_like(b))
        delta=((find(b,t+h0)[3]+find(b,t-h0)[3])-2*G)/(h0*h0)
        low=np.tanh(b)**2*(1./3+t*t/30+np.tanh(b)**2/5)/(1-t*t)**1.5
        assert min(delta-low)>-5.e-6

def test_field_identity_and_commutator():
    rng=np.random.default_rng(7847)
    for c in [-1/3,.25,0.,1/3]:
        F=c*Z+np.sqrt(1-c*c)*X
        bases=[(u,r) for u,r,_ in choices(2,c)]
        for _ in range(12):
            # Local filtering fixes Bob's marginal. Real coordinates give y=0.
            y=gram(rng.normal(size=(4,4)))
            b=reduce(y)[1]
            U=np.kron(I2,np.linalg.inv(root(b*2)))
            y=U@y@U.T
            alpha,_=reduce(y)
            if np.vdot(alpha,X)<0:
                y=np.kron(Z,I2)@y@np.kron(Z,I2)
                alpha,_=reduce(y)
            z,x=[np.vdot(alpha,N).real for N in [Z,X]]
            d=np.hypot(x,z)
            b=x*np.arctanh(d)/d
            p,v=tables(y,bases=bases)
            e=np.vdot(y,np.kron(X,F)).real/(1-x*x)
            V=np.eye(4)+e*np.kron(X-x*I2,F)
            a1,a2=2*(p[0]-p[1])
            k,L,h,j,J,e1,e2,x0,r,s,err=gauge(b,z,(a1-a2)/2)
            assert abs(x0-x)<2.e-12 and err<2.e-12
            A=np.kron(bloch(r,0,a1),proj(ket(2)))+np.kron(bloch(s,0,a2),proj(ket(2,1)))
            C=root(A)@root(V)
            S0=16*(h*h+(h*h-j*j)**2/(8*(h*h+j*j)))
            rc=np.linalg.norm(C-adj(C))**2/4
            brute=info(y,bases=bases)
            assert rc>=.5*c*c*e*e*S0-1.e-13
            assert abs(.5*np.trace(C@C).real-(1+c*e*k-rc))<1.e-12
            assert abs(brute['gap']-(L+relative(y,A/2)-brute['r']))<2.e-12
            assert L-c*e*k+rc>=-1.e-11

def test_moment_quadrature():
    for n in [2,4,8]:
        d,a,b=eval_m(0.,0.,.21,.2,-np.sqrt(8)*.2,0.,n,-1/3)
        assert abs(d)<1.e-13
        d,a,b=eval_m(.39,0.,1.,0.,0.,0.,n,-1/3)
        assert abs(d)<1.e-13

def test_remainder_and_series_certificates():
    first_field()
    second_field()
    assert sum(rectangles())==166117
    arb_markov()

def test_commuting_example():
    y=commuting()
    assert min(np.linalg.eigvalsh(y))>0.
    assert min(np.linalg.eigvalsh(y.reshape(2,3,2,3).transpose(2,1,0,3).reshape(6,6)))<0.
    s=crossed(y)
    assert max(abs(s[k]) for k in ('lossZ','lossX'))<2.e-14
    assert min(s[k] for k in ('q','r','gap'))>1.e-4
    alpha,beta=reduce(y)
    assert np.allclose(alpha,bloch(-1/16,0,-1/8))
    for M,H in [(Z,proj(ket(3))-.375*np.eye(3)),(X,.75*proj(unit(np.ones(3)))-.25*np.eye(3))]:
        assert np.allclose(reduce(np.kron(M,np.eye(3))@y)[1],beta@H)

def test_tracial_determinant():
    rng=np.random.default_rng(61569)
    D=Z;F=(2*np.sqrt(2)*X-Z)/3
    U=np.kron(I2,np.stack([ket(3),unit([0.,1.,1.])],axis=1))
    for _ in range(200):
        p=gram(random_vec(rng,(4,3)))
        A=np.kron(I2,np.linalg.inv(root(2*reduce(p)[1])))
        p=A@p@adj(A)
        alpha=reduce(p)[0]
        u=np.array([np.vdot(M,alpha).real for M in (Z,X)])
        s=np.array([np.vdot(np.kron(M,N),p).real for M,N in [(Z,D),(X,F)]])
        t=U@p@adj(U)
        gap=info(t)['gap']
        assert gap>=np.linalg.det([u,s])**2/(10.-4.*u@u)-1.e-13
        l=rng.uniform(0,1)
        y=l*t+(1.-l)*np.kron(gram(random_vec(rng,(2,2))),proj(unit([0.,1.,-1.])))
        assert info(y)['gap']>=l*(1.+11*l)*gap/12.-1.e-12

def test_tracial_discriminant():
    rng=np.random.default_rng(299587)
    for sign in [1,-1]:
        a=rng.random(10000)*.99999999
        d=a*sign*rng.random(10000)
        z=(a+d)/2;v=(a-d)/2
        b=.001+3*rng.random(10000)
        u,xg,xA,g=find(b,z)
        s1,_,A1,g1=find(b,a)
        s2,_,A2,g2=find(b,d)
        # Use full commutator including the second diagonal bound.
        R1=np.sqrt(1.+A1);R2=np.sqrt(1.+A2)
        h=a/R1;r=d/R2;l=R1-R2;m=s1/R1-s2/R2
        W=(h+r)**2+(h*r)**2/(h*h+r*r)
        W+=.5*((1-u)**2*(l+m)**2+(1+u)**2*(l-m)**2)
        K=1./(10-4*(z*z+u*u))
        H=(g1+g2)/2-g-K*(u*v)**2
        L=W/18-K*(z*(1-u*u))**2
        J=(s2-s1)/12-K*z*u*v*(1-u*u)
        ix=z<=u
        for expr in [H,L,J,H*L-J**2]:assert min(expr[ix])>=-2.e-12
