"""Numerical cross-check for two arbitrary binary partitions of the qutrit bases.
Natural logs, Q standard. Independent of the scalar certificate programs.
"""
from check_oblique_states import T, hessian, e2, k, lower, equal
from cqc import *

def bundle(y):
    return np.column_stack((y[:,0],y[:,1:].sum(1)))
q=np.array([1.,0.,0.])
r=np.sqrt([1.,2.,0.])/np.sqrt(3.)
w=np.array([0.,0.,1.])
W=np.stack((q,np.array([0.,1.,0.])),axis=1)
M=np.column_stack((q,np.array([0.,1.,1.])/np.sqrt(2.),np.array([0.,1.,-1.])/np.sqrt(2.)))
N=np.kron(I2,M)
def mix(y,sig,l):
    D=np.kron(I2,W)
    return l*D@y@D.conj().T+(1.-l)*np.kron(sig,proj(w))
def example():
    F=(2*np.sqrt(2.)*X-Z)/3
    y=(np.kron(I2+(X+Z)/8,I2)+np.kron(I2,Z/32)+
       np.kron(Z/2,Z)+np.kron(3*X/8,F)-np.kron(Y/2,Y))/4
    return mix(y,bloch(.1,0.,.25),.5)
def B0(H,x):
    return (x.conj()@H@x).real

def verify(y):
    # Q part conditions on the singleton q or its orthogonal complement.
    state=N@y@N.T
    Q,R=tables(state)
    IQ,IR=MI(bundle(Q)),MI(bundle(R))
    equal(IQ,MI(Q),'split Q')
    equal(IR,MI(R),'split R')
    U=np.kron(fourier(2),np.eye(3))
    rho=U.conj().T@y@U
    P,C,L=rho[:3,:3],rho[:3,3:],rho[3:,3:]
    alpha,beta=reduce(rho)
    H=P-L
    p,b=B0(beta,q),B0(beta,r)
    lam=1-B0(beta,w)
    a=p/lam
    X1=H[0,0].real/p
    X2=H[1:,1:].trace().real/(1-p)
    Z1=2*C[0,0]/p;Z2=2*C[1:,1:].trace()/(1-p)
    x=p*X1+(1-p)*X2
    z=p*Z1+(1-p)*Z2
    K=H-x*beta
    V=p*(1-p)*(X1-X2)**2
    G=S(alpha)+S(beta)-S(y)-IQ-IR
    loss=hessian(K,beta)-B0(K,r)**2/(b*(1-b))
    lower(G,0.,'actual gap')
    lower(loss,0.,'metric')
    R0=e2(C,P,L)-p*abs(Z1)**2*T(X1**2)-(1-p)*abs(Z2)**2*T(X2**2)
    E=2*(p*k(X1,Z1.real)+(1-p)*k(X2,Z2.real)-k(x,z.real))
    E0=2*(p*k(X1,abs(Z1))+(1-p)*k(X2,abs(Z2))-k(x,abs(z)))
    lower(2*G,loss+E0+R0,'coarse residual')
    wt=T(X2**2+Z2.real**2)-T(X2**2)
    v=H[1,1].real-beta[1,1].real*X2
    V0=v*v*(1./beta[1,1].real+1./beta[2,2].real)
    lower(2*G,loss+E+wt*V0,'merge cost')
    lower(E,-.215*V,'global cap')
    lower(E0,-.215*V,'phase cap')
    if x*z.real*(X1-X2)*(Z1-Z2).real<0 and x*(X1-X2)>0:
        lower(E,-V*3*wt/(1+6.8*wt),'increase')
    if abs(X1-X2)<1.e-10:return (G,loss,E,E0,R0)
    # Odd tests with the two different denominators.
    h=2*(H[0,1]-(X1+X2)*beta[0,1]/2)
    eta=h/(np.sqrt(p*(1-p))*(X1-X2))
    B=0.;R1=0.
    for j in range(10):
        t=np.arange(3,12,2)
        s=3*(((j+1)/10)**t-(j/10)**t)/t
        pol=np.array([1.,-X1*X1-X2*X2,(X1*X2)**2])
        n=s@np.convolve(pol,pol)
        A1=Z1*(s[0]-s[1]*X2**2)
        A2=Z2*(s[0]-s[1]*X1**2)
        J=P[0,1]*(1-X2)*A2-L[0,1]*(1+X1)*A1
        J1=P[1,0]*(1-X1)*A1-L[1,0]*(1+X2)*A2
        R1+=(abs(J)**2/(P[0,0]+L[1,1]).real+abs(J1)**2/(P[1,1]+L[0,0]).real)/(3*n)
        d=(1-X1**2)*abs(A1)**2-(1-X2**2)*abs(A2)**2
        u=(X1+X2)/2
        c0=(1-u*X1)*A1-(1-u*X2)*A2
        c1=(X1-X2)*(A1-A2)/2
        B+=d*d/(4*n*(abs(c0)**2+abs(c1)**2-2*(p*X1-(1-p)*X2)*(c0.conjugate()*c1).real))
    lower(R0,R1,'odd part')
    lower(R1,B*abs(eta)**2*V/3,'coarse prices')
    if 5/16<=p<=11/16:lower(E0,-1.8*B*V,'chord')
    # Gram test from real coordinates only
    b0=b/lam
    u=a+3*b0-2;v=3*a+b0-2
    coef=(1+4/15*((2*a-1)**2+u*u/2))/24
    da,db=coef*u*u,coef*v*v
    D0=(a+b0-2/3)/2+u*v*coef
    D=D0-lam*a*b0
    J=wt/((1-a)*(1-p)/(1-lam)*(1+wt)-da*wt)
    A=a*(1-p)
    def pay(A,j,d,g,w):
        z=g+j*w*w
        return A*z/((A-d-j*d*d)*z+(D-j*d*w)**2)
    den=(b0-D0)
    lower(loss+wt*V0,pay(A,J,da,db,den)*V,'penalty')
    if D<0 and max(pay(A,0.,da,db,0.),pay(b0*(1-b),0.,db,da,0.))<=.215:
        lower(loss,(max(0.,2.8-abs(eta.real)))**2*V/11,'negative geometry')
    return G,loss,E,E0,R0

def run(n=2048):
    rng=np.random.default_rng(27939)
    y=example()
    print("Example",info(N@y@N.T),flush=True)
    print("Spectra",np.linalg.eigvalsh(y),np.linalg.eigvalsh(
        y.reshape(2,3,2,3).transpose(2,1,0,3).reshape(6,6)),flush=True)
    print("Decomposition",verify(y),flush=True)
    count=np.zeros(3,dtype=int)
    for i in range(n):
        a=gram(random_vec(rng,(4,5)))
        t=gram(random_vec(rng,(2,3)))
        if i%3==1:
            v,u=rng.uniform(.13,.59,2)
            k0=rng.uniform(.01,.13)
            m=(2*np.sqrt(2.)*X-Z)/3
            a=(.997*((np.kron(I2+v*X+u*Z,I2)+k0*np.kron(Z,Z)+2.5*k0*np.kron(X,m))/4)
                 +.003*a)
            t=.996*bloch(v,-.04,u)+.004*t
            if np.linalg.eigvalsh(a)[0]<=0:a=.6*a+.1*np.eye(4)
        if i%3==2:
            A=rng.normal(size=(2,2));t=gram(A)
            B=rng.normal(size=(4,4));a=gram(B)
        m=1/(1+np.exp(rng.uniform(-8.,8.)))
        if i%4==0:m=rng.uniform(.87,.9999)
        G,L,E,R,T0=verify(mix(a,t,m))
        count+=np.array([E<0,R<0,L+R<0],int)
    print("trials, negative projected, negative radial, metric + radial negative",n,count)
if __name__=='__main__':run()
