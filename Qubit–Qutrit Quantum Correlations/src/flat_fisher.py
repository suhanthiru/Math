"""Optimize a qutrit Fisher information over all bases flat to a fixed ray.

q is the first standard basis vector. No assumption about the other
two columns of its basis. The proof is in manuscript/flat.tex.
Floating point helper, with a separate exact certificate for an example.
"""
import numpy as np
from numpy.linalg import eigh, cholesky, solve
from scipy.optimize import minimize
from coherence_relax import mean

I=np.eye(3)
P=np.diag([1.,0.,0.])
Te=np.array([[1,1,1],[np.sqrt(2),-np.sqrt(.5),-np.sqrt(.5)],
             [0,np.sqrt(1.5),-np.sqrt(1.5)]])/np.sqrt(3)
def matrices(real=False):
    vs=[]
    g=[]
    for a,b in ((0,1),(0,2),(1,2)):
        E=np.outer(I[a],I[b])
        for phase in ([1] if real else [1,1j]):
            vs.append((phase*E+np.conj(phase)*E.T)/np.sqrt(2))
            g.append(.5 if not a else -1.)
    return np.array(vs+[np.diag([0.,1.,-1.])/np.sqrt(2)]),np.diag(g+[-1.])

def dot(H,K): return np.sum((H.conj()*K).real,axis=(-1,-2))
def adj(M): return M.conj().swapaxes(-1,-2)
def cov(B,F):
    d=dot(F,B)
    return (F.reshape(len(F),9).conj()@(B@F).reshape(len(F),9).T).real-np.outer(d,d)

def secular(M,h,J):
    # Whiten the positive form and diagonalize the indefinite one.
    L=cholesky((M+M.T)/2)
    d,V=eigh(solve(L,solve(L,J).T))
    u=V.T@solve(L,h)
    a,b=-1/d[-1],-1/d[0]
    assert a<0<b
    def candidate(t,end=False):
        m=1+t*d
        zero=(m<1e-10) if end else np.zeros(m.shape,dtype=bool)
        if np.linalg.norm(u[zero])>1.e-11*np.linalg.norm(u): return None
        y=u/np.where(zero,1,m)
        y[zero]=0
        v=d@(y*y)
        if end:
            if not np.any(zero) or d[zero][0]*v>0:return None
            y[np.flatnonzero(zero)[0]]=np.sqrt(max(0.,-v/d[zero][0]))
        return float(u@y),float(t),solve(L.T,V@y)
    for t in a,b:
        res=candidate(t,True)
        if res is not None:return res
    for _ in range(95):
        t=(a+b)/2
        if t==a or t==b:break
        v=d@((u/(1+t*d))**2)
        if v>0:a=t
        else:b=t
    return candidate((a+b)/2)

def basis(F):
    """Diagonalize F and flatten q within each eigenspace."""
    d,V=eigh(F)
    if np.linalg.norm(d)<1.e-16:return Te.copy()
    near=np.flatnonzero(np.diff(d)<1.e-8*np.linalg.norm(d))
    if not len(near):return V
    i=near[0]
    A=V[:,i:i+2]
    # Multiplication by an orthogonal change after fixing phases.
    u=A[0].conj()/np.linalg.norm(A[0])
    v=np.array([-u[1].conj(),u[0].conj()])
    V[:,i:i+2]=A@np.column_stack([u+v,u-v])/np.sqrt(2.)
    return V

def optimum(B,H,real=False):
    F,J=matrices(real)
    val,t,y=secular(cov(B,F),dot(F,H),J)
    D=np.einsum('i,ijk->jk',y,F)
    return val,t,D,basis(D)

def curved(B,k,real=False,kind='log'):
    """Best margin in the covariance test for K_B - k V_P - V_R.

    Nonnegative result means that one scalar multiplier works for
    every tangent and every q-flat projective measurement.
    """
    F,J=matrices(real);p=B[0,0].real
    A,U=eigh(B)
    if kind=='log':
        L=mean(A,A)
    elif kind=='simpson':
        L=(A[:,None]+A+np.sqrt(A[:,None]*A))/3
    elif kind=='harmonic':
        a,b=np.meshgrid(A,A)
        L=(a+b)/2-(a-b)**2/(6*(a+b))
    else:raise ValueError(kind)
    C=cov(B,F)
    def covmean(X):
        return U@(L*(adj(U)@X@U))@adj(U)
    D=P-p*I
    E=F-dot(F,B)[:,None,None]*I
    G=covmean(E)
    g=dot(E,covmean(D))
    v=dot(D,covmean(D))
    N=C-(F.reshape(len(F),9).conj()@G.reshape(len(F),9).T).real
    N-=k/(p*(1-p)-k*v)*np.outer(g,g)
    from scipy.optimize import minimize_scalar
    def obj(x):
        return -np.linalg.eigvalsh(N+x*J)[0]
    r=minimize_scalar(obj,bounds=(-2.,2.),method="bounded",options={"xatol":1.e-12})
    return -r.fun,r.x,N,J

def fisher(B,H,U):
    return np.sum((adj(U)@H@U).diagonal().real**2/(adj(U)@B@U).diagonal().real)

def direct(B,H,rng,n=3):
    # The lower 2 rows of a q-flat unitary may be rotated by any U(2).
    def value(v):
        t,a,b,c=v
        r,s=np.cos(t),np.sin(t)
        u,w=np.exp(1j*a),np.exp(1j*b)
        T=Te.astype(complex)
        T[1:]=np.exp(1j*c)*np.array([[r*u,s*w],[-s/w,r/u]])@T[1:]
        return -fisher(B,H,T)
    return max(-minimize(value,rng.uniform(-np.pi,np.pi,4),method="BFGS",
                         options={"gtol":2.e-9}).fun for _ in range(n))

def test():
    rng=np.random.default_rng(7969)
    n=800
    err=flat=dif=0.
    positive={k:0 for k in ('log','simpson','harmonic')}
    for i in range(n):
        W=rng.normal(size=(2,3,3))+1j*rng.normal(size=(2,3,3))
        B=W[0]@adj(W[0])+.03*I
        B/=np.trace(B)
        H=W[1]+adj(W[1])
        H-=I*np.trace(H)/3
        H/=np.linalg.norm(H)
        val,t,D,V=optimum(B,H)
        flat=max(flat,np.max(abs(abs(V[0])**2-1/3)))
        err=max(err,abs(fisher(B,H,V)-val))
        if i<50:
            ob=direct(B,H,rng,5)
            assert ob<=val+1.e-7
            dif=max(dif,abs(ob-val))
        for k in positive:
            margin,r,*_=curved(B,.215,kind=k)
            positive[k]+=int(margin>0)
    print('random cases',n,'max flatness error',flat,'max reconstructed error',err)
    print('direct multistart, 50 cases, maximum absolute deviation',dif)
    print('strict test counts at k=.215',positive)
    assert flat<1.e-6 and err<1.e-6
    # Centered real data with a repeated spectrum and a secular endpoint.
    for H in [I*0,np.diag([0.,1.,-1.]),np.outer(I[0],I[1])+np.outer(I[1],I[0]),
              np.ones((3,3))-I]:
        B=I/3
        val,t,D,V=optimum(B,H)
        print('boundary/degenerate spectrum',round(val,10),round(t,10),np.round(eigh(D)[0],8))
        assert np.isclose(fisher(B,H,V),val) and np.allclose(abs(V[0])**2,1/3)

if __name__=="__main__": test()
