"""Cross-check all 1275 monomials before symmetry reduction by a local phase average."""
from exchange_basis import *
from collections import defaultdict
def rank(A,p=101):
    X=A.copy()%p
    j=0
    for i in range(X.shape[1]):
        a=np.flatnonzero(X[j:,i])
        if not a.size:continue
        X[[j,j+a[0]]]=X[[j+a[0],j]]
        X[j]=X[j]*pow(int(X[j,i]),-1,p)%p
        X[j+1:]=(X[j+1:]-np.outer(X[j+1:,i],X[j]))%p
        j+=1
    return j

def unpack():
    # L maps monomials in 50 arbitrary real coefficients to twice the 50 averaged coordinates.
    R=[];I=[];L=np.zeros((50,50,50),np.int64);a=0
    for tag,g in elements():
        n=len(g[0][0])
        l,r=np.tril_indices(n)
        addr=np.arange(a,a+len(l))
        for B,C in g:
            m=len(R)
            L[addr,m+l,m+r]+=2//len(g)
            R.extend(B);I.extend(C)
        a+=len(l)
    assert len(R)==a==50
    return np.array(R),np.array(I),L

def equations(R,I):
    def marg(X):return X.reshape(-1,3,3,3,3).trace(axis1=2,axis2=4)
    F=np.eye(9,dtype=np.int64).reshape(3,3,3,3).transpose(1,0,2,3).reshape(9,9)
    A=[]
    for Z in (R,I):
        mu=marg(Z)
        A.extend([mu-np.eye(3,dtype=np.int64)*mu,marg(F@Z@F)-mu,marg(Z@F)-2*mu])
    return np.array(A).transpose(1,0,2,3).reshape(len(R),-1)

def audit_rank(R,I):
    X=np.eye(81,dtype=np.int64).reshape(81,9,9)
    U=X+T(X)
    V=X-T(X)
    Z=U*0
    Y=equations(np.concatenate([U,Z]),np.concatenate([Z,V]))
    assert rank(Y)==31
    assert np.all(equations(R,I)==0)
    assert rank(np.column_stack((R.reshape(50,-1),I.reshape(50,-1))))==50
    print('modulo 101: constraints rank at least 31, independent solutions at least 50, sum 81')

def audit_quantities(R,I,L,targets):
    def C(a):return np.einsum('i,ijk->jk',a,L)
    def symm(X):return X+X.T
    def norm(R,I):
        X=R.reshape(50,-1);Y=I.reshape(50,-1)
        return X@X.T+Y@Y.T
    def tr(Z):return Z.trace(axis1=1,axis2=2)
    mu=R.reshape(50,3,3,3,3).trace(axis1=2,axis2=4)
    t=tr(mu)
    F=np.eye(9,dtype=np.int64).reshape(3,3,3,3).transpose(1,0,2,3).reshape(9,9)
    P,D,V=targets
    assert np.array_equal(4*symm(C(P)),np.outer(t,t)-2*norm(mu,mu*0))
    assert np.array_equal(symm(C(D)),4*(np.outer(t,t)-norm(R,I)))
    # R−FRF = 2(V + V*) on an ordinary input, recalling 4R here.
    assert np.array_equal(symm(C(V)),8*norm(R-F@R@F,I-F@I@F))
    print('matched P,D and exchange norm before averaging')

def audit_minors(R,I,L,blocks):
    # Twirl each pair of matrix entries by keeping precisely the weights
    # summing to zero. The flip and entry conjugate are summed explicitly.
    w=defaultdict(list)
    B=np.eye(3,dtype=np.int64)
    for i,j,k,l in product(range(3),repeat=4):
        w[tuple(B[i]+B[j]-B[k]-B[l])].append((i,j,k,l))
    W=np.array([[[int(a==((p+1)%3) and b==((p+2)%3))-int(b==((p+1)%3) and a==((p+2)%3))
                  for b in range(3)] for a in range(3)] for p in range(3)],np.int64)
    F=np.eye(9,dtype=np.int64).reshape(3,3,3,3).transpose(1,0,2,3).reshape(9,9)
    X=np.array(sample())
    Y=np.zeros((len(X),3,3,3,3,50,50),np.int64)
    for f in [np.eye(9,dtype=np.int64),F]:
        for sign,Z in [(1,R),(-1,I)]:
            H=(f@Z@f).reshape(50,3,3,3,3)
            T0={}
            for a,ind in w.items():
                J=np.zeros((len(X),3,3,50),np.int64)
                for i,j,k,l in ind:J[:,j,l]+=np.outer(X[:,i]*X[:,k],H[:,i,j,k,l])
                T0[a]=J
            for a,V in T0.items():
                U=T0[tuple(-v for v in a)]
                Y+=sign*np.einsum('tijr,tklq->tikjlrq',V,U)
    Z=np.einsum('pik,tikjlrq,bjl->tpbrq',W,Y,W,optimize=True)
    expected=np.einsum('tpbi,irq->tpbrq',np.array(blocks[-len(X):]),L,optimize=True)
    assert np.array_equal(Z+Z.swapaxes(-1,-2),expected+expected.swapaxes(-1,-2))
    print('verified all 19 exterior matrices on 1275 unreduced real monomials')
if __name__=='__main__':
    R,I,L=unpack()
    targets,names,blocks=table()
    audit_rank(R,I)
    audit_quantities(R,I,L,targets)
    audit_minors(R,I,L,blocks)
    print('passed')
