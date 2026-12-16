"""Numerical stress tests for the two uniform-bias proofs.
The asymptotic claims are analytic. This code does not assign a strip width.
"""
import numpy as np
from scipy.special import xlogy
from cqc import I2, X,Y,Z, info,gram,random_vec,reduce,ket,unit,proj,fourier,S,bloch
from controls import crossed

def adj(a):return a.conj().T

def logmean(x,y):
    d=np.broadcast_to(x-y,np.broadcast_shapes(np.shape(x),np.shape(y)))
    out=np.asarray((x+y)/2).copy()
    return np.divide(d, np.log(x)-np.log(y), out=out, where=abs(d)>1.e-8*(x+y))

def pairing(a,b,k,l):
    u,V=np.linalg.eigh(a);w,U=np.linalg.eigh(b)
    M=logmean(u[:,None],w[None,:])
    r=adj(V)@k@U;s=adj(V)@l@U
    return np.vdot(r,s/M).real,np.vdot(r,(u[:,None]+w-2*M)*s),np.vdot(r,M*s)

def entropy(t):
    p=(1+t)/2
    return -xlogy(p,p)-xlogy(1-p,1-p)

def f(t):return np.log(2.)-entropy(t)
def rel(u,t):return f(u)-f(t)-(u-t)*np.arctanh(t)
def T(d):return np.arctanh(d)/d if abs(d)>1.e-7 else 1.+d*d/3
def f0(d):return 1.-1/T(d)
def fprime(d):return (1/(1-d*d)-T(d))/(d*T(d)**2) if abs(d)>1.e-5 else 2*d/3
def residue(x,z,u,v):
    w=np.hypot(x,z)
    return (f(np.hypot(u,v))-f(w)-T(w)*(x*(u-x)+z*(v-z))-rel(u,x)-rel(v,z))

def biases(rho):
    a,b=reduce(rho)
    osc=lambda k:reduce(np.kron(k,np.eye(3))@rho)[1]
    return [np.vdot(o,a).real for o in (X,Y,Z)],b,osc(X),osc(Z)

def metric_checks(rho,rng):
    (x,y,z),b,h,g=biases(rho)
    s=crossed(rho)
    w,V=np.linalg.eigh(b)
    root=(V*np.sqrt(w))@adj(V)
    I=np.eye(3)
    for k,n,F,L in [(h,x,fourier(3),s['lossX']),(g,z,I,s['lossZ'])]:
        K=k-n*b
        d=(adj(F)@K@F).diagonal().real/(adj(F)@b@F).diagonal().real
        D=(F*d)@adj(F)
        v=np.vdot(b,D@D).real
        assert pairing(b,b,K,K)[0]-v<=2*L+2.e-11
        assert np.linalg.norm(root@D-D@root)**2<=6*L+2.e-11
        assert np.vdot(K,D).real<=v+1.e-13
        for _ in range(4):
            e=unit(random_vec(rng,(3,)))
            assert abs(np.vdot(e,(K-b@D)@e).real)**2<=8*L*np.vdot(e,b@e).real+1.e-13
    A,B=rho[:3,:3],rho[3:,3:];C=rho[:3,3:]
    a=reduce(rho)[0];corr=S(A)+S(B)-S(rho)-entropy(z)+S(a)
    E=pairing(A,B,C,C)[0]
    assert corr>=E-.5*T(z)*(x*x+y*y)-3.e-11
    Q=proj(ket(3));R=proj(fourier(3)[:,0])
    d=np.trace(g@Q).real/np.trace(b@Q).real
    PHI=pairing(A,B,I,I)[1].real
    assert PHI>=f0(z)+np.trace(b@Q).real*(f0(d)-f0(z)-fprime(z)*(d-z))-2.e-11
    H=T(z)*(x-1j*y)*I+R
    assert 2*E>=4*np.vdot(C,H).real-np.vdot(b,adj(H)@H).real+pairing(A,B,H,H)[1].real-2.e-11
    for D,F,W,U,V,K,N,loss,measured in [
        (g,h,np.eye(3),ket(3),unit([0,1,1]),z,x,s['lossX'],s['q']),
        (h,g,fourier(3),fourier(3)[:,0],unit([2,-1,-1]),x,z,s['lossZ'],s['r'])]:
        def wt(e):return np.vdot(e,b@e).real
        def value(e,H):return np.vdot(e,H@e).real/wt(e)
        t=wt(U);t1=wt(V)
        d=value(U,D);e=value(U,F)
        d0=(K-t*d)/(1-t);e0=(N-t*e)/(1-t)
        J=measured-t*rel(d,K)-(1-t)*rel(d0,K)
        assert J>=-1.e-12
        v=loss-J+t*residue(N,K,e,d)+(1-t)*residue(N,K,e0,d0)+d0**2/6*t1*(value(V,F)-e0)**2
        assert v<=s['gap']+2.e-11
    return s['gap']

def edge(rng,i):
    # Fixed rays q,r with real positive overlap, then the common kernel.
    W=np.stack([ket(3),unit([0,1,1]),unit([0,1,-1])],axis=1)
    x=rng.uniform(.002,.15)
    z=[x*.8,rng.uniform(.3,.6),.97][i%3]
    t=rng.uniform(.01,3.)
    d=rng.uniform(-.95,.95) if i%2 else z-.003
    # Compose a strictly positive Gram perturbation of the aligned q eigenspace.
    M=np.diag([1.,np.sqrt(t)])
    H=adj(M)@M
    sigma=(np.kron(I2,H)+np.kron(Z,H@np.diag([d,z])))/(2*H.trace())
    U,V=np.linalg.eigh(sigma)
    F=(V*np.sqrt(U))+x*.1*random_vec(rng,(4,4))
    J=np.kron(I2,W[:,:2])
    G=J@gram(F)@adj(J)
    a=10**(-rng.uniform(1.5,4.))
    return (1-a)*np.kron(bloch(x,0.,z),proj(W[:,2]))+a*G

def run(seed=120384,n=240):
    rng=np.random.default_rng(seed)
    values=[]
    for i in range(n):
        y=gram(random_vec(rng,(6,6))) if i%2==0 else edge(rng,i//2)
        values.append(metric_checks(y,rng))
    # Check two determinants in the rare block including unbalanced eigenvalues.
    ratios=[]
    for _ in range(12*n):
        z=rng.uniform(.0001,.9999);d=rng.uniform(-.99999,.99999);t=10.**rng.uniform(-5.,5.)
        gam=lambda u,v:u+v-2*logmean(u,v)
        k=gam((1+d)/2,t*(1-z)/2)+gam((1-d)/2,t*(1+z)/2)
        j=f0(d)-f0(z)-fprime(z)*(d-z)
        B=f0(d)-f0(z)
        assert k+1.e-12 >= (d+z)**2/6
        assert B*B<=j*(f0(d)+(d+z)**2/3)+2.e-12
        if j>1.e-10:ratios.append(B*B/(j*(f0(d)+4*t*f0(z)+2*k)))
    print('states',n,'minimum raw gap',min(values),'largest squared ratio',max(ratios))
    print('METRIC, COHERENCE, REGROUPING AND LIMIT CHECKS PASSED')
if __name__=='__main__':run()
