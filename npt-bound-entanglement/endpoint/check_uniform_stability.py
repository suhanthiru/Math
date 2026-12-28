"""Finite controls for uniform-stability.md. NumPy, Python 3, assertions on."""
from itertools import product, combinations
from functools import lru_cache
import numpy as np
import check_sharp_margin as m
from check_sharp_margin import iso, z, normsq, partial, eq, ge, val
from check_sharp_window import eye, kron, blocks, outer, b, t0
@lru_cache(maxsize=None)
def hbasis(n):
    tab=[outer(v) for v in eye]
    for i,j in combinations(range(3),2):
        X=np.outer(eye[i],eye[j])
        tab.extend([(X+X.T)/np.sqrt(2),1j*(X-X.T)/np.sqrt(2)])
    return np.array([kron(f) for f in product(tab,repeat=n)]).reshape(9**n,-1)
def test(X,n):
    H=hbasis(n)
    v=H.conj()@X.ravel()
    W=np.array([v.real,v.imag]).reshape((2,)+(9,)*n)
    p=normsq(X)
    if not p:return 0.,np.zeros_like(X)
    eq(normsq(W),p)
    A=np.zeros_like(W)
    # Evaluate all subsystem swaps by real matrix flattening.
    for key in product((0,1),repeat=n+1):
        if key[0]:continue
        order=np.argsort(key)
        Y=W.transpose(order)
        B=Y.reshape(-1,9**sum(key))
        V=(B@B.T)@B if B.shape[0]<B.shape[1] else B@(B.T@B)
        A+=V.reshape(Y.shape).transpose(np.argsort(order))
    A/=p*2**n
    acc=np.vdot(A,W)/p
    F=1-acc
    Z=2*(acc*W-A)
    K=((Z[0]+1j*Z[1]).ravel()@H).reshape(X.shape)
    eq(np.vdot(X,K),0.)
    ge(4*p*F*(1-F),normsq(K))
    return F,K
def w(C):
    s=np.linalg.svd(C,compute_uv=False)
    return .5+((s[0]-s[1])**2/normsq(C) if s[0] else 0.)
def g(C,n):
    p,l,_=val(C)
    return b**(-n)*(partial(C,(3,)*n,[t0]*n)-b**(n-1)*(p-l/3))
def slices(C):
    d=len(C)//3
    idx=range(3)
    for i,j in product(idx,repeat=2):
        if i!=j:yield 1/3,eye[i],eye[j]
    for i,j in combinations(idx,2):
        ix=[i,j]
        S=C.reshape(3,d,3,d)[ix,:,:,:][:,:,ix,:].reshape(2*d,2*d)
        U,s,W=np.linalg.svd(S,full_matrices=False)
        B=np.zeros((2,2),complex)
        for V in (U,W.conj().T):
            T=(V[:,:2]*np.sqrt(s[:2])).reshape(2,-1)
            B+=T@T.conj().T
        V=eye[:,ix]@np.linalg.eigh(B)[1]
        for base in (V,*(V@np.array([[1.,1.],[a,-a]])/np.sqrt(2.) for a in (1,1j))):
            for x,y in (base.T,base.T[::-1]):
                yield 1/3,x,y
def local(C,n):
    V=blocks(C,n,0)
    T=V.trace(axis1=0,axis2=1)
    D=T/np.linalg.norm(T) if T.any() else np.eye(1,len(T))[0]
    H=V@D.conj()
    a,W=np.linalg.eigh((H+H.conj().T)/2)
    H=(W*np.maximum(a,0))@W.conj().T
    H=H/np.linalg.norm(H) if H.any() else outer(eye[0])
    X=np.einsum('ij,ijk->k',H.conj(),V).reshape(3**(n-1),-1)
    U=C-np.kron(H,X)
    # In this test eta need only dominate the initial basis slack.
    # Also calculate the loss and trace bound with a valid proxy for max L.
    eta=max(normsq(U)/20,0.)
    ev=np.linalg.eigh(H)[1]
    for A in (eye,ev):
        W=np.einsum('ai,abk,bj->ijk',A.conj(),V,A)
        L=sum(np.linalg.norm(W[i,i]) for i in range(3))**2-normsq(T)
        eta=max(eta,L/4)
    x=(normsq(C)-normsq(T))/3
    ge(6*eta*abs(x)+48*eta**2,normsq(X)*normsq(T)-abs(np.vdot(X,T))**2)
    return H,X,U,eta,x,T.reshape(X.shape)
def check(C,n):
    p=normsq(C)
    F,K=test(C,n)
    W=w(C)
    G=g(C,n)
    ge(510*G,p*W*F)
    for eps in (1e-3,.2):
        Z=eps*z(*C.shape)
        Y=C+Z
        Fy,_=test(Y,n)
        ge(4*normsq(Z),abs(normsq(Y)*(Fy-F)-2*np.vdot(K,Z).real))
        ge(2*np.linalg.norm(Z),abs(w(Y)-W)*np.sqrt(p))
    H,X,U,e,x,T=local(C,n)
    f,j=test(X,n-1)
    ge(4*normsq(U),p*(F-f))
    su=0.
    ep=ed=eg=ew=ef=0.
    for a,u,v in slices(C):
        A=np.einsum('i,iajb,j->ab',u.conj(),C.reshape(3,len(X),3,len(X)),v)
        h=u.conj()@H@v
        su+=a*h.conjugate()*(A-h*X)
        y,l,d=val(A)
        fc,_=test(A,n-1)
        ep+=a*y
        ed+=a*d
        eg+=a*g(A,n-1)
        ew+=a*y*w(A)
        ef+=a*y*w(A)*fc
    eq(su,-H.trace()*(T-H.trace()*X)/3)
    eq(ep,b*p+x)
    ge(ew,b*p*W+abs(x)/2)
    eta0=(ep+ed-b*(p+val(C)[2]))/(3*b*b)
    eq(G,eg/b+eta0)
    ge(eta0,0.)
    # (12) holds for any eta dominating the two local errors used in (8),
    # whereas the paper chooses the basis maximizing L.
    ge(ef,b*p*W*F-340*e)
    ge(60*e+.5*f*abs(x),abs(2*w(X)*np.vdot(j,su).real))
def example(n,i):
    a=iso(3**n)
    c=iso(3**n)
    if i%4:
        a=kron([iso(3)[:,:2 if j==i%n else 1] for j in range(n)])
        c=a.copy()
        if i%4==2:c=c*np.array([1.,-1.])
        if i%4==3:c=np.linalg.qr(c+1e-4*z(*c.shape))[0]
    return (a*np.array([1.,[0.,.45,1.][i%3]]))@c.conj().T*np.exp(.8j)
if __name__=='__main__':
    assert __debug__
    for n in (2,3):
        for i in range(24):
            check(example(n,i),n)
        check(np.zeros((3**n,3**n),complex),n)
        print(n,'qutrits, 25 cases, maximum discrepancy or negative slack',m.worst)
    assert m.worst<1.e-10
    print('passed')
