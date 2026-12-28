"""Independent finite controls for sharp-ppt-margin.md. Python 3 and NumPy."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import numpy as np

rng=np.random.default_rng(261202372)
def z(*dims):
    return rng.normal(size=dims)+1j*rng.normal(size=dims)

def iso(n):
    return np.linalg.qr(z(n,2))[0]

def normsq(X):
    return np.vdot(X,X).real

def val(C):
    sv=np.linalg.svd(C,compute_uv=False)
    p=normsq(C)
    l=sum(sv[:2])**2
    return p,l,2*p-l

def partial(C,dims,t):
    k=len(dims)
    y=0.
    for bit in product((0,1),repeat=k):
        r=k
        c=1.
        T=C.reshape(dims*2)
        for i in reversed(range(k)):
            if bit[i]:
                T=T.trace(axis1=i,axis2=i+r)
                r-=1
                c*=-t[i]
        y+=c*normsq(T)
    return y

worst=0.
def eq(a,b):
    global worst
    worst=max(worst,float(np.max(np.abs(a-b))))

def ge(a,b):
    global worst
    worst=max(worst,b-a)

def exact(d,t):
    # All coefficients on matrix units using Fractions, including
    # the off-diagonal entries in the block on diagonal units.
    for i,j,k,l in product(range(d),repeat=4):
        v=(i==k and j==l)-t*(i==j and k==l)
        u=(1-(d if i==j else 2)*t)*(i==k and j==l)
        for a,b in combinations(range(d),2):
            if {i,j,k,l}<={a,b}:
                u+=t*(2*(i==k and j==l)-(i==j and k==l))
        assert u==v

def check(dims,j):
    d,*rest=dims
    m=prod(rest)
    s=[1/d,.5,rng.random()/d][j%3]
    ts=[s if k==1 else min(1/a,s)*([1.,0.,rng.random()][(k+j//3)%3] if j%3 else 1.) for k,a in enumerate(dims)]
    t=ts[0]
    X,Y=iso(d*m),iso(d*m)
    if j%5==0:Y=X
    if j%5==1:
        X=np.kron(iso(d)[:,0:1],iso(m))
        Y=X.copy()
    if j%5==2:
        X=np.kron(iso(d),iso(m)[:,0:1])
    sv=np.array([1.,[0.,1.,rng.random(),1.e-6][j%4]])
    sv=sv/np.linalg.norm(sv)
    C=(X*sv)@Y.conj().T
    A=(X*np.sqrt(sv)).reshape(d,-1)
    B=(Y*np.sqrt(sv)).reshape(d,-1)
    p,l,delta=val(C)
    W=C.reshape(d,m,d,m)
    tau=normsq(W.trace(axis1=0,axis2=2))
    allD=allZ=0.
    blocks=np.zeros((d,d))
    Z=np.zeros_like(blocks)
    for i,k in product(range(d),repeat=2):
        pk,lk,dk=val(W[i,:,k,:])
        blocks[i,k]=dk
        Z[i,k]=2*pk-normsq(A[i])*normsq(B[k])
        ge(dk,Z[i,k])
    allD=blocks.sum()
    allZ=blocks.sum()-np.trace(blocks)+np.trace(Z)
    eq(Z.sum(),delta)
    ge(allZ,p+tau-l)
    ge(allD,allZ)
    P=np.zeros((d*d,d*d),dtype=complex)
    def terms():
        ee=np.eye(d)
        for i,k in product(range(d),repeat=2):
            yield (1-d*t if i==k else 1-2*t),ee[i],ee[k]
        for i,k in combinations(range(d),2):
            idx=[i,k]
            K=W[idx,:,:,:][:,:,idx,:].reshape(2*m,2*m)
            L,s1,R=np.linalg.svd(K,full_matrices=False)
            H=np.zeros((2,2),dtype=complex)
            for Q in (L,R.conj().T):
                XX=(Q[:,:2]*np.sqrt(s1[:2])).reshape(2,-1)
                H+=XX@XX.conj().T
            V=ee[:,idx]@np.linalg.eigh(H)[1]
            S=0.
            for basis in (V,*(V@np.array([[1,1],[c,-c]])/np.sqrt(2.) for c in (1,1j))):
                for u,v in (basis.T,basis.T[::-1]):
                    Z0=np.einsum('i,iajb,j->ab',u.conj(),W,v)
                    S+=val(Z0)[2]*.5
                    yield t,u,v
            ge(S,val(K)[2]*.5)

    ep=ed=eqn=0.
    for w,u,v in terms():
        ge(w,0.)
        g=np.kron(u,v.conj())
        P+=w*np.outer(g,g.conj())
        slice0=np.einsum('i,iajb,j->ab',u.conj(),W,v)
        a,b,c=val(slice0)
        ep+=w*a
        ed+=w*c
        eqn+=w*partial(slice0,tuple(rest),ts[1:])
    I=np.eye(d).ravel()
    eq(P,np.eye(d*d)-t*np.outer(I,I))
    eq(ep,p-t*tau)
    ge(ed,t*delta+(d-2)*t*allZ+(1-d*t)*allD)
    ge(ed,(1-t)*delta)
    ge(ed,t*delta+(1-2*t)*(p+tau-l))
    ge((1-2*s)*ep+s*ed,(1-t)*(p-s*l))
    value=partial(C,dims,ts)
    eq(eqn,value)
    ge(value,(p-s*l)*prod(1-b for k,b in enumerate(ts) if k!=1))

if __name__=='__main__':
    assert __debug__
    for d in range(2,9):
        for t in (F(0),F(1,d),F(2,3*d)):
            exact(d,t)
    print('exact decomposition checks',21)
    count=0
    for dims in ((2,3),(3,2,3),(3,3,3),(3,3,3,3),(4,4,4),(5,3,2),(6,3),(7,5),(8,3)):
        for j in range(12):
            check(dims,j)
            count+=1
    print('inputs',count,'worst identity error or negative slack',worst)
    k=0
    for d,n in ((2,5),(3,4),(3,5),(4,3),(5,3),(6,2)):
        for r in (0.,.19,1.):
            C=np.zeros((d**n,d**n))
            C[0,0]=1.
            C[d**(n-1),d**(n-1)]=r
            eq(partial(C,(d,)*n,[1/d]*n),(1-1/d)**(n-1)*(1+r*r-(1+r)**2/d))
            k+=1
    print('sharpness checks',k,'maximum error',worst)
    assert worst<1.e-11
    print('passed')
