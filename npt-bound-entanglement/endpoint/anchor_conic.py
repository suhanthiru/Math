"""Orthogonal or rank-deficient local trace constraints on crossed vectors.
No SDP modules. The response matrix is evaluated by literal slot swaps."""
from itertools import product
import numpy as np
import scipy.linalg as la
def dyad(a,b):return np.outer(a,b.conj())
def partial(C,n,traced):
    T=C.reshape((3,)*(2*n));m=n
    for i in sorted(traced,reverse=True):
        T=np.trace(T,axis1=i,axis2=m+i)
        m-=1
    return T.reshape(3**m,3**m)
def q(C,n,t=.5):
    return sum((-t)**sum(s)*la.norm(partial(C,n,np.flatnonzero(s)))**2
               for s in product(range(2),repeat=n))
def W(M,n,t=.5,shift=0.):
    # M may carry several input columns after the first two axes.
    d=3**n
    A=M.reshape((3,)*(2*n)+M.shape[2:])
    for i in range(n):A=A-t*A.swapaxes(i,i+n)
    return A.reshape(M.shape)-shift*M
def L(a,n,t=.5,shift=0.):
    D=len(a)
    X=np.eye(D)[:,None,:]*a[None,:,None]
    return np.einsum('j,ijk->ik',a.conj(),W(X,n,t,shift))
def frame(a):
    E=la.null_space(a.conj()[None,:])
    return E
def response(a,b,n,t=.5,shift=0.):
    # C = a d^* - c b^*. Response is (c, conjugate(d)).
    T=W(np.outer(a,b),n,t,shift)
    A=L(b,n,t,shift)
    B=L(a,n,t,shift).conj()
    G=np.block([[A,-T],[-T.conj().T,B]])
    return G,A,B,T
def solve(a,b,n,t=.5,shift=0.):
    G,A,B,T=response(a,b,n,t,shift)
    D=len(a)
    U=la.block_diag(frame(a),np.eye(D))
    e,v=la.eigh(U.conj().T@G@U,subset_by_index=(0,0))
    w=U@v[:,0]
    C=dyad(a,w[D:].conj())-dyad(w[:D],b)
    return float(e[0]),C
def root(X,Y,kind):
    # Along z=(1,t), an unnormalized a b^* is quadratic.
    def f(z):
        H=dyad(X@z,Y@np.array([-z[1].conjugate(),z[0].conjugate()]))
        if kind=='orth':return np.trace(H)
        if kind=='entry':return H[0,-1]
        if kind=='local':return la.det((X@z).reshape(3,-1)@np.conj(Y@np.array([-z[1].conjugate(),z[0].conjugate()])).reshape(3,-1).T)
        raise ValueError(kind)
    k=6 if kind=='local' else 2
    u=np.exp(2j*np.pi*np.arange(k+1)/(k+1))
    c=np.fft.fft([f(np.array([1,t])) for t in u])/(k+1)
    if abs(c[-1])<1.e-13:
        z=np.array([0.+0.j,1.])
    else:
        v=np.roots(c[::-1])
        z=np.array([1.,v[np.argmin(abs(v))]])
    z=z/la.norm(z)
    return z
def expand(X,Y,z):
    v=np.array([-z[1].conjugate(),z[0].conjugate()])
    a=X@z;b=Y@v
    r,s=la.norm(a),la.norm(b)
    a/=r;b/=s
    c=-s*(X@v);d=r*(Y@z)
    k=a.conj()@c
    c-=k*a;d-=k.conj()*b
    return a,b,c,d
def deflate(A,B,T,a,b):
    # Use triangular square roots, with A=R^*R and B=S^*S.
    R=la.cholesky(A);S=la.cholesky(B)
    D=la.solve_triangular(R,T,trans='C')
    D=la.solve_triangular(S,D.T,trans='T').T
    u=R@a;v=S@b.conj()
    f=la.norm(u)**2
    r=max(la.norm(D@v-u),la.norm(D.conj().T@u-v),abs(la.norm(v)**2-f))
    s=la.svdvals(D-dyad(u,v)/f)[0]
    return r,s
def wedge_test(a,b,c,d,n,shift=0.):
    # Apply two copies of P-shift by contractions of simple tensors, not a 3^(4n) matrix.
    # The outer product pairs have labels (ket, bra) for a single factor.
    x=c-a*(a.conj()@c)
    y=d-b*(b.conj()@d)
    Q=1/np.sqrt(2.)
    U=[(Q,a,x),(-Q,x,a)]
    V=[(Q,b,y),(-Q,y,b)]
    AA=[(1.,a,a)];BB=[(1.,b,b)]
    def w(A,B,X,Y):
        return np.vdot(np.outer(A,B),W(np.outer(X,Y),n,shift=shift))
    def meet(M,N,F,H):
        z=0.
        for (i,A,B),(j,X,Y),(k,C,D),(l,K,L) in product(M,N,F,H):
            z+=i*j*k*l*w(A,X,C,K)*w(B,Y,D,L)
        return z
    h=w(a,b,a,b)
    g=meet(U,V,AA,BB)
    left=meet(U,BB,U,BB)
    right=meet(AA,V,AA,V)
    return max(abs(g-(h*w(x,y,a,b)-w(x,b,a,b)*w(a,y,a,b))),
          abs(left-(h*w(x,b,x,b)-abs(w(x,b,a,b))**2)),
          abs(right-(h*w(a,y,a,y)-abs(w(a,y,a,b))**2)))
def check():
    rng=np.random.default_rng(159212)
    def iso(D):return la.qr(rng.normal(size=(D,2))+1j*rng.normal(size=(D,2)),mode='economic')[0]
    for n in range(1,5):
        D=3**n;errors=np.zeros(10);cnt=0
        for k in range(6):
            X=iso(D);Y=iso(D)*np.array([1.,(k+1)/6])
            C=X@Y.conj().T
            for h in ['orth','entry']+(['local'] if n>1 else []):
                z=root(X,Y,h)
                a,b,c,d=expand(X,Y,z)
                if h=='orth':g=abs(a.conj()@b)
                elif h=='entry':g=abs(a[0]*b[-1])
                else:g=abs(la.det(partial(dyad(a,b),n,range(1,n))))
                shift=0. if k%2==0 else -.003
                G,A,B,T=response(a,b,n,shift=shift)
                x=np.r_[c,d.conj()]
                err,s=deflate(A,B,T,a,b)
                value=(x.conj()@G@x).real
                lo,H=solve(a,b,n,shift=shift)
                assert (lo>=-1.e-9)==(s<=1.+1.e-9)
                E=[g,la.norm(C-dyad(a,d)+dyad(c,b)),abs(a.conj()@c),abs(la.norm(x)-la.norm(C)),
                  abs(q(C,n)-shift*la.norm(C)**2-value),la.norm(G@np.r_[a,b.conj()]),
                  abs(lo+shift-q(H,n)),abs(la.norm(H)-1),err,wedge_test(a,b,c,d,n,shift)]
                errors=np.maximum(errors,E)
                cnt+=1
        print('n',n,'constructions',cnt,'max errors',errors,flush=True)
        assert errors.max()<2.e-10
        a=np.eye(D)[:,0];b=np.eye(D)[:,1]
        lo,H=solve(a,b,n)
        G,A,B,T=response(a,b,n)
        err,s=deflate(A,B,T,a,b)
        assert max(abs(lo),abs(q(H,n)),err,abs(s-1))<2.e-10
        print('product zero',lo,'deflated norm',s,flush=True)
        lo,H=solve(a,b,n,shift=.01)
        G,A,B,T=response(a,b,n,shift=.01)
        err,s=deflate(A,B,T,a,b)
        print('shift .01',lo,'deflated norm',s,flush=True)
        assert max(abs(lo+.01),abs(q(H,n)),err)<2.e-10 and s>1.01
if __name__=='__main__':check()
