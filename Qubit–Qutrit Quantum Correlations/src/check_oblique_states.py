"""Check the oblique two-qubit proof against direct complex density matrices.
These are floating point regression tests. For the global interval certificates
use check_oblique.rs, check_oblique_bob.py and oblique_integer.rs.
"""
from cqc import *
import math

def logmean_inverse(l,r):
    l,r=np.broadcast_arrays(l,r)
    return np.divide(np.log(l)-np.log(r),l-r,out=2/(l+r),
                     where=abs(l-r)>1.e-8*(l+r))
def hessian(a,b): # metric for H=a at b
    w,V=np.linalg.eigh(b)
    return np.sum(abs(V.conj().T@a@V)**2*logmean_inverse(w,w[:,None]))
def e2(C,P,T):
    a,U=np.linalg.eigh(P)
    b,V=np.linalg.eigh(T)
    return 2*np.sum(abs(U.conj().T@C@V)**2*logmean_inverse(a[:,None],b))
def binary(x):
    return H(np.array([1+x,1-x])/2)
def k(x,z):
    return binary(x)+binary(z)-binary(np.hypot(x,z))-np.log(2.)
def lower(x,y,label):
    if y-x>2.e-9*(1+abs(x)+abs(y)):
        raise ArithmeticError((label,x,y))
def equal(x,y,label):
    lower(x,y,label);lower(y,x,label)
def T(s):
    return np.arctanh(np.sqrt(s))/np.sqrt(s) if s>1.e-10 else 1.+s/3.
def m_axis(c):
    a,b=math.sqrt((1+c)/2),math.sqrt((1-c)/2)
    return np.array([[a,-b],[b,a]])
def certificate(y,c=-1/3,details=False):
    # X eigenbasis on Alice. Z has real off-diagonal entries.
    P,C,L=y[:2,:2],y[:2,2:],y[2:,2:]
    A,beta=reduce(y)
    p=beta.diagonal().real
    hj=P-L
    xs=hj.diagonal().real/p
    x=p@xs
    zs=2*C.diagonal()/p
    z=p@zs
    j,mi=tables(y,bases=[(fourier(2),I2),(I2,m_axis(c))])
    Q,R=MI(j),MI(mi)
    K=hj-x*beta
    a=(P.trace().real,L.trace().real)
    G=S(A)+S(beta)-S(y)-Q-R
    loss=S(beta)-a[0]*S(P/a[0])-a[1]*S(L/a[1])-R
    e=2*(S(A)-p@np.array([binary(np.hypot(v,abs(w))) for v,w in zip(xs,zs)])
         -Q-binary(x)+p@np.array([binary(v) for v in xs]))
    e_rad=2*(p@np.array([k(v,abs(w)) for v,w in zip(xs,zs)])-k(x,abs(z)))
    lower(e,e_rad,'radial')
    V=np.dot(p,(xs-x)**2)
    lower(e_rad,-.215*V,'directional')
    res=e2(C,P,L)-sum(q*abs(w)**2*T(v*v) for q,v,w in zip(p,xs,zs))
    lower(2*G,2*loss+e+res,'metric and crossed')
    lower(res,0.,'metric')
    D=m_axis(c)@Z@m_axis(c).T
    metric=hessian(K,beta)-np.vdot(K,D).real**2/(1-np.vdot(beta,D).real**2)
    lower(2*loss,metric,'Bob loss')
    d=p[0]-p[1]
    t=1-d*d
    b=2*beta[0,1]
    r=b.real/np.sqrt(t)
    ell=c*np.sqrt(t/(1-c*c))-d*r
    m=1-r*r
    xx=(xs[0]+xs[1])/2
    P0=(xs[0]-xs[1])/2
    if abs(P0)<1e-13:
        return None
    H0=2*(hj[0,1]-xx*beta[0,1])/(np.sqrt(t)*P0)
    H1=H0.real
    rr=d*d+t*r*r
    lhs=(m-ell*H1)**2/(m*(m+ell*ell))+(r-d*H1)**2*sum(rr**i/(2*i+3) for i in range(10))
    lower(metric,V*lhs,'Bob projection')
    lower(lhs,(2.8-abs(H1))**2/11 if abs(H1)<=2.8 else 0.,'Bob inside')
    if abs(d)>=3/8:lower(lhs,.215,'Bob outside')
    # Project the residual first onto odd polynomials on disjoint bands.
    # Compute each test twice, from the matrix entries and the reduced formula.
    W=odd=0.
    U,V0=xs
    g=1-xs*xx
    kk=np.dot([p[0],-p[1]],xs)
    T0=np.array([P[0,0].real+L[1,1].real,P[1,1].real+L[0,0].real])
    for i in range(10):
        a,b=i/10,(i+1)/10
        n=np.arange(3,12,2)
        w=3*(b**n-a**n)/n
        pol=np.array([1,-U**2-V0**2,U**2*V0**2])
        norm=w@np.convolve(pol,pol)
        z0=zs*(w[0]-w[1]*xs[::-1]**2)
        M=P@np.diag(z0*(1-xs))-np.diag(z0*(1+xs))@L
        om=(abs(M[0,1])**2/T0[0]+abs(M[1,0])**2/T0[1])/(3*norm)
        odd+=om
        E0=g[0]*z0[0]-g[1]*z0[1]
        E1=P0*(z0[0]-z0[1])
        den=abs(E0)**2+abs(E1)**2-2*kk*(E0.conjugate()*E1).real
        num=((1-U*U)*abs(z0[0])**2-(1-V0*V0)*abs(z0[1])**2)**2
        wi=0. if den==0. else num/(4*norm*den)
        W+=wi
        lower(om,V*abs(H0)**2*wi/3,'projection')
        # Wronskian calculation by least squares.
        def test(a,b):
            f0=((1+xx)*a+P0*b)/4
            f1=((1-xx)*a-P0*b)/4
            return np.array([f0*(1-V0)*z0[1]-f1*(1+U)*z0[0],
                      f0*(1-U)*z0[0].conjugate()-f1*(1+V0)*z0[1].conjugate()])/np.sqrt(T0)
        ot=test(2*beta[0,1],np.sqrt(t)*H0)
        equal(om,np.vdot(ot,ot).real/(3*norm),'odd entries')
        u=test(1.,0.);v=test(0.,1.)
        if np.linalg.norm(u)>1.e-10:
            v-=u*(np.vdot(u,v)/np.vdot(u,u))
            equal(wi*P0*P0,np.vdot(v,v).real/norm,'Gram determinant')
    lower(res,odd,'odd')
    if abs(d)<3/8:
        lower(e_rad+1.8*W*V,0.,'chord')
        lower(metric+res,V*2.8**2*W/(3+11*W),'minimization')
    lower(G,0.,'gap')
    if details:
        return dict(G=G,loss=loss,metric=metric,E=e,E_rad=e_rad,residual=res,odd=odd,V=V,W=W,
                    x=x,z=z.real,d=d)
    return e_rad<0,abs(d)<3/8

def run(count=1250,seed=23063):
    rng=np.random.default_rng(seed)
    count0=count1=0
    for i in range(count):
        if i%3==1:
            # Force negative correlated bias changes at Q including complex phases.
            x,z=rng.uniform(.1,.63,2)
            u=rng.uniform(.002,.32)
            p=rng.uniform(.25,.75)
            a=bloch(z-u,rng.normal()*.012,x+u)
            b=bloch(z+u,rng.normal()*.012,x-u)
            H0=np.kron(p*a,proj(ket(2)))+np.kron((1-p)*b,proj(ket(2,1)))
            lam=max(np.linalg.eigvalsh(H0)[0],.01)
            W=random_vec(rng,(4,4))
            y=H0+lam*(W+W.conj().T)*.055
            y+=np.eye(4)*max(0.,.00001-np.linalg.eigvalsh(y)[0])
            y/=np.trace(y).real
        else:
            y=gram(random_vec(rng,(4,int(rng.integers(1,8)))))
            e=10**rng.uniform(-7,-.2)
            y=(1-e)*y+e*np.eye(4)/4
        c=rng.choice([-1/3,1/3,rng.uniform(-1/3,1/3)])
        m=certificate(y,c)
        if m is not None:
            count0+=int(m[0]);count1+=int(m[1] and m[0])
    print('oblique comparisons',count,'negative radial costs',count0,'inside',count1)
if __name__=='__main__':
    run()
