"""Floating point stress tests of the links in the purity proof.
Expressions are checked before combining their worst-case constants.
The rational and Lean tests supply the finite proof, independently.
"""
from cqc import *
from coherence_relax import T,ff,mean
from numpy.linalg import eigh
def adj(A):return A.conj().T
def norm(A):
    return np.linalg.norm(A)
def need(t,x):
    if not t:raise ArithmeticError(x)
def scores(B,K,U):
    p=np.diag(adj(U)@B@U).real
    f=np.diag(adj(U)@K@U).real/p
    return (U*f)@adj(U),p@(f*f)
def budget(B,x,K,z,n,name,r):
    """P,T and aggregate coordinates can also be unphysical."""
    p=B.diagonal().real
    Vd=K.diagonal().real/p
    X=x+Vd
    if max(abs(X))>1+1e-12:return 0
    F,m=scores(B,K,fourier(3))
    a,U=eigh(B)
    L=np.sum(abs(adj(U)@K@U)**2/mean(a,a))-m
    V=p@(Vd*Vd)
    off=F[0,1];t=abs(off)
    raw=B[[1,2,0],[2,0,1]]*off.conjugate()/max(t,1e-30)
    eps=np.sqrt(2/3)*norm(p-1/3)
    a=1/3-eps
    b=5/12
    h=np.sqrt(2)*norm(raw)
    u=np.sqrt(2)*norm(raw.real-raw.real.mean())
    v=np.sqrt(max(0.,h*h-u*u))
    c=(u+3*np.sqrt(2)*eps*v)/np.sqrt(2*a)
    l=1/3-eps/2-min(h/2,u/np.sqrt(12)+v/2)-v*(v+np.sqrt(2)*u)
    N=K-(B@F+F@B)/2
    Ld=norm(np.diag(N))**2/b
    Lo=norm(N-np.diag(np.diag(N)))**2/b
    need(Ld+Lo<=L+1e-13,'loss')
    need(np.sqrt(V)<=c*t+np.sqrt(max(0.,min(L,Ld*b/a)))+1e-11,'diag')
    pairs=np.triu_indices(3,k=1)
    need(np.min(abs(K[pairs]))>=l*t-np.sqrt(b*Lo/2)-1e-11,'off')
    if L>=.215*V or V<1e-24:return 0
    need(max(abs(Vd))<4/15,'range')
    Z=z.real;Y=z.imag
    y=p@Y; yy=p@Z
    g=lambda s,v:ff(s*s+v*v)-ff(s*s)-ff(v*v)
    k=2*(p@g(X,Z)-g(x,yy))
    J=2*(p@(ff(X*X+abs(z)**2)-ff(X*X+Z*Z))-ff(x*x+abs(p@z)**2)+ff(x*x+yy*yy))
    need(J>=9/40*p@((Y-y)**2)+14/75*y*y*V-1e-12,'phase')
    A=3*(n[:,None]/(1-r[:,None]**2*X**2)).sum(0)
    r0=Z*A
    Z0=np.sqrt(r0@r0+r0.sum()**2)
    need(-k<=V*min(.215,3.1*(.93+4.25*eps)*Z0**2)+1e-12,'bias')
    H=K+x*B
    P=(B+H)/2
    T0=(B-H)/2
    M=P@np.diag((1-X)*A*z)-np.diag((1+X)*A*z)@T0
    W=M+adj(M)
    q=.25*norm(W)**2/(3*(8/35)*b)
    i,j=pairs
    phase=K[i,j].conj()/np.maximum(abs(K[i,j]),1e-30)
    e=phase*B[i,j]
    zeta=(1-x*X)*A*Y
    right=(abs(K[i,j])*(r0[i]+r0[j])-e.real*(Vd[i]*r0[i]+Vd[j]*r0[j])
            -e.imag*(zeta[j]-zeta[i]))
    need(np.max(abs((phase*W[i,j]).real-right))<1e-12,'rotation')
    ob=(l*t-np.sqrt(b*Lo/2)-h*np.sqrt(.5*V/a))*Z0
    need(ob<=np.sqrt(max(0.,(4/7+7.4*h*h/a)*(q+J)))+1e-11,'combination')
    need(L+J+k+q>=-1e-12,'sign')
    return 1

def gen():
    rng=np.random.default_rng(874513)
    R=fourier(3)
    I=np.eye(3)
    j,g=np.polynomial.legendre.leggauss(72)
    r=(1+j)/2
    n=.5*g*r*r*(1-r*r)
    count=0
    exact=0
    for i in range(7000):
        target=1. if i%4 else rng.random()
        far=i%6==1
        W=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))
        B=W+adj(W)
        B-=I*np.trace(B)/3
        if i%3==0:
            B-=np.diag(np.diag(B))
            C=adj(R)@B@R
            B-=R@np.diag(C.diagonal())@adj(R)
        B=(I/3+B*(target/np.sqrt(96)/norm(B)))
        if i%2==0:
            # Nearly commuting, with a variable 2D complementary block.
            P=np.outer(R[:,0],R[:,0].conj())
            Q=I-P
            w=Q@B@Q+P@B@P-I/3
            B=I/3+(w+(B-I/3)*rng.uniform(0.,.052))*(target/np.sqrt(96)/norm(w))
            B=I/3+(B-I/3)*target/(np.sqrt(96)*norm(B-I/3))
            F=R@np.diag([.45,-.2,-.2+rng.uniform(-.026,.026)])@adj(R)
        else:
            F=R@np.diag(rng.uniform(-.5,.5,3))@adj(R)
        F-=I*np.trace(F@B)
        K=(B@F+F@B)/2
        if far:K+=(W+adj(W)-I*np.trace(W+adj(W))/3)*.06
        else:
            K+=np.diag(np.diag(K))*(rng.uniform(-.1,.3) if i%2==0 else rng.uniform(-.3,1.3))
        x=rng.uniform(-.92,.92)
        K*=min(1.,.17*(1-abs(x))/norm(K))
        X=x+K.diagonal().real/B.diagonal().real
        z=np.sqrt(1.-X*X)*np.exp(2j*np.pi*rng.random(3))
        z*=rng.random(3) if i%13 else np.ones(3)
        if i%4==0 and i%13:
            # A nearly common transverse coordinate stresses the quadratic term in y.
            z=np.sign(z.real)*abs(z)*.35+1j*np.sqrt(1.-max(X*X))*(.55+1.e-2*rng.normal(size=3))
        exact+=int(i%13==0)
        count+=budget(B,x,K,z,n,i,r)
    print(7000,'loss and transfer tests;',count,'low-loss cases;',exact,'pure conditional lists sampled')
    need(count>100,'coverage')
if __name__=='__main__':gen()
