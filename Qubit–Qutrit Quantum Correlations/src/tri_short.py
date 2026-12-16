"""Try a mix of holomorphic and Hermitian features."""
import numpy as np
import scipy.linalg as la
from triangular import features
def hol(w,x,y):
    h=np.stack([w*w,np.roll(w,1)*np.roll(w,-1)],axis=1)
    W=np.exp(2j*np.pi/3)
    d=2*(x*W**np.arange(3)).real
    return np.hstack([d[:,None]*h,(np.roll(d,-1)-np.roll(d,1))[:,None]*h/3,
                 y*np.roll(h,-1,axis=0),y.conjugate()*np.roll(h,1,axis=0)])
def experiment():
    K=np.vstack([hol(np.array(v),x,y) for v,x,y in [([1,0,0],1,0),([1,1,1],0,1),([0,1,-1],1,-1)]]).real
    J=np.kron(np.array([[1,0,0,0],[0,-1,0,0],[0,0,0,1],[0,0,1,0]]),np.eye(2))
    B=[la.null_space(np.vstack([J-t*np.eye(8),K])) for t in [1,-1]]
    B=[np.array([[0,0,0,1,0,0,0,0],[0,0,-1,0,1,0,-1,0],[0,0,-1,0,0,1,0,-1]]).T]
    print(la.norm(K@B[0]))
    rng=np.random.default_rng(1531)
    X=[];y0=[]
    for w in rng.normal(size=(200,5))+1j*rng.normal(size=(200,5)):
        h=hol(w[:3],*w[3:]);f=features(w[:3],*w[3:])
        extra=[]
        for b in B:
            v=h@b
            m=(v.conj().T@v).real
            extra.extend((m*2-np.diag(m.diagonal()))[np.triu_indices(m.shape[0])])
        X.append([*f[:-1],*extra]);y0.append(f[-1])
    X=np.array(X)
    print(X.shape,la.norm(X@la.lstsq(X,y0)[0]-y0),np.round(la.svdvals(X),6))
    M=la.lstsq(X[:,:7],X[:,7:])[0]
    import sympy as sp
    from fractions import Fraction
    D=np.column_stack((X,y0))
    from scipy.linalg import qr
    _,_,p=qr(D[:,:13],pivoting=True)
    r=[0,1,2,3,4,5,6,*[q for q in p if q>=7]]
    r=next([*range(7),i,j] for i in range(7,13) for j in range(i+1,13) if np.linalg.matrix_rank(X[:,[*range(7),i,j]])==9)
    print(r)
    T=la.lstsq(X[:,r],D)[0]
    A=sp.Matrix([[sp.Rational(str(Fraction(float(u)).limit_denominator(1000))) for u in row] for row in T])
    print(A)
    z=sp.symbols('a0:13')
    print(sp.linsolve((A[:,:13],A[:,13]), *z))
    import cvxpy as cp
    t=cp.Variable();v=cp.Variable(X.shape[1])
    eq=la.svd(X,full_matrices=False)
    U,s,V=eq
    l=sum(s>1e-6)
    c=[V[:l]@v==(U[:,:l].T@y0/s[:l]),v[:3]>=t,v[6]>=t,
       cp.bmat([[v[3],v[5]],[v[5],v[4]]])-t*np.eye(2)>>0]
    p=7
    for b in B:
        k=b.shape[1];H=np.zeros((k,k),int);H[np.triu_indices(k)]=np.arange(p,p+k*(k+1)//2)
        H=np.maximum(H,H.T);p+=k*(k+1)//2
        c.append(v[H]-t*np.eye(k)>>0)
    prob=cp.Problem(cp.Maximize(t),c)
    print(prob.solve(solver='CLARABEL'),v.value)
if __name__=='__main__':experiment()
