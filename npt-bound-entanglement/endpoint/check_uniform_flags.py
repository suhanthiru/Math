"""Exact checks for uniform-flags.md. No optimization, external data or random search."""
from fractions import Fraction as F
from itertools import product
import random
import numpy as np

def brackets():
    # Exponentiate the entropy inequality after clearing rational exponents.
    def s(a,b):
        x=(2*b)**a*b**(b-a)*5**b-(6**b)*(a**a)*(b-a)**(b-a)
        return int(x>0)-int(x<0)
    assert s(67,1831)<0<s(61,1667)
    assert F(36592,10**6)<F(67,1831)<F(61,1667)<F(36593,10**6)
    assert (F(6,5)**2*F(5,9))==F(4,5)==F(6,5)*F(2,3)
    assert F(6,5)**2/3<1
    print("threshold bracket 0.036592 to 0.036593 and three union-bound bases checked")

def orthogonal():
    # Twice each ternary rotation as M + sqrt(3) N.
    I=np.eye(3,dtype=np.int64)
    Z=0*I
    y=[]
    for i in [0,1]:
        S=-I.copy();S[i,i]=2
        T=Z.copy()
        T[(i+2)%3,(i+1)%3]=1;T[(i+1)%3,(i+2)%3]=-1
        y.append([(2*I,Z),(S,T),(S,-T)])
    y.append([(2*np.roll(I,i,axis=0),Z) for i in range(3)])
    def mul(u,v):
        a,b=u;c,d=v
        return a@c+3*b@d,a@d+b@c
    G=[mul(w,mul(v,u)) for u,v,w in product(*y)]
    for a,b in G:
        g,h=mul((a,b),(a.T,b.T))
        assert np.array_equal(g,64*I) and not h.any()
    for e in np.eye(9,dtype=np.int64).reshape(-1,3,3):
        u,v=sum(np.stack(mul((a@e,b@e),(a.T,b.T))) for a,b in G)
        assert np.array_equal(u,64*9*np.trace(e)*I) and not v.any()
    print("27 real rotations, all orthogonal and full matrix twirl verified over Q(sqrt(3))")

def q_int(C,n):
    X=C.reshape([3]*(2*n))
    for j in range(n):
        Y=np.moveaxis(X,(j,j+n),(0,1))
        Y=2*Y-np.eye(3,dtype=np.int64).reshape((3,3)+(1,)*(2*n-2))*Y.trace(axis1=0,axis2=1)
        X=np.moveaxis(Y,(0,1),(j,j+n))
    return F(int((C*X.reshape(C.shape)).sum()),2**n)

def direct():
    # Intersecting ternary affine flags. The transfer formula does not need the twirl.
    L=np.array([0,1,2,1])
    T=range(3)
    flags=[(L*i+s)%3 for i,s in product(T,T)]
    H=np.zeros((3,3**5),dtype=np.int64)
    for (i,s),z in zip(product(T,T),flags):
        idx=int(z@np.array([27,9,3,1]))
        for j in T:H[j,((i+j)%3)*81+idx]=1
    assert np.array_equal(H@H.T,9*np.eye(3,dtype=np.int64))
    for C in [np.array([[3,-1,4],[0,0,0],[1,0,-2]],dtype=np.int64),
              np.array([[1,0,0],[0,1,0],[0,0,0]],dtype=np.int64)]:
        O=[np.roll(np.eye(3,dtype=np.int64),i,axis=0) for i in T]
        v=F(2,9)*q_int(C,1)
        diag=[O[i]@C@O[i].T for i,s in product(T,T)]
        def b(A,B):
            return F(int((A*B).sum()))-F(int(A.trace()*B.trace()),2)
        for i,x in enumerate(flags):
            for j,y in enumerate(flags):
                a=int((x==y).sum())
                v+=F((-1)**(4-a),16*81)*b(diag[i],diag[j])
                if i//3!=j//3:v+=q_int(O[i//3]@C@O[j//3].T,1)/81/2**a
        exact=q_int(H.T@C@H,5)/81
        assert exact==v
        print("direct five-site transfer",exact)

def digits(d):
    return np.array(list(product(range(3),repeat=d)),dtype=np.int16)
def sample():
    # 100 auxiliary flags, m=8. Last five seed coordinates independent on any pair.
    rng=random.Random(837227)
    cols=[r for r in product(range(3),repeat=5) if any(r) and next(x for x in r if x)==1]
    C=rng.sample(cols,100)
    A=np.array([[rng.randrange(3) for _ in range(3)]+list(v) for v in C],dtype=np.int16)
    A=A*np.array([[rng.randrange(1,3)] for _ in C],dtype=np.int16)%3
    B=A[:,3:]
    assert np.all(B.any(axis=1))
    assert not ((B[:,None,:]+B[None,:,:])%3==0).all(axis=2).any()
    assert len(np.unique(B,axis=0))==len(C)
    U=digits(9)
    P=U[np.arange(len(U)),np.argmax(U!=0,axis=1)]
    U=U[P==1]
    assert len(U)==9841
    D=(U[:,:8]@A.T+U[:,8:])%3!=0
    dist=D.sum(axis=1)
    assert min(dist)>2
    # Bit sets fit in two uint64 words.
    W=np.packbits(np.pad(D,((0,0),(0,28))),axis=1).copy().view(np.uint64)
    a,b=W.T
    for i in range(0,len(a),96):
        sl=slice(i,i+96)
        assert np.all((a[sl,None]&a[None,:])|(b[sl,None]&b[None,:]))
    q=3**9
    # Absolute error per unit square norm divided by 2/q
    shift=~U[:,:8].any(axis=1)
    assert sum(shift)==1 and np.all(dist[shift]==100)
    cost=sum(2**int(j) for j in dist[~shift])
    bound=F(2*cost+q,2**101)
    assert bound<F(1,1000)
    print("101 sites",q,"labels, minimum distance",min(dist),"two-uniform, intersecting")
    print("relative transfer error <=",bound,"< 1/1000")

if __name__=='__main__':
    brackets();orthogonal();direct();sample()
