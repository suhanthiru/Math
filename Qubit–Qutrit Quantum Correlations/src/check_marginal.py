"""Regression of the qutrit marginal lemma, including the sharp
orientation rule and a check rejecting a stronger one-sided shortcut.
All computations here are exploratory in binary64. See Marginal.lean.
"""
from beta_law import coefficient,ops
from cqc import *
from check_oblique_states import lower,equal
def pd(d,J):
    P=np.diag(d-d.mean())
    return J@P@J.conj().T

def test(B,D,F):
    U=fourier(3)
    p=B.diagonal().real
    q=(U.conj().T@B@U).diagonal().real
    a,b=[sum((w-1/3)**2) for w in (p,q)]
    W,Z=[sum((w-1/3)**2/w) for w in (p,q)]
    x,y=b*W/a,a*Z/b
    equal(np.prod(p)+np.prod(q),1./27+np.linalg.det(B).real,'determinant')
    lower(np.sqrt(3)-1,min(x,y),'choose')
    c=coefficient(B,'basic',x>y)
    lower(c,1./(1.+4*min(x,y)),'basic Fisher')
    f,d=[np.trace(B@H).real for H in (F,D)]
    J=D+F
    equal(np.linalg.norm(B@J-J@B)**2,
          b*np.trace(D@D).real+a*np.trace(F@F).real-2*d*f,'commutator')
    return min(x,y),max(x,y),c

def run(count=8000):
    rng=np.random.default_rng(723135)
    U=fourier(3);I=np.eye(3)
    c=np.sqrt(3)-1
    D=ops[0];F=ops[2]
    s=I*(1+c)/3-(proj(I[:,0])+proj(U[:,0]))*c/2
    m=test(s,D,F)
    equal(m[0],c,'sharp')
    print('sharp scalar test',m)
    L=[]
    for j in range(count):
        H=pd(rng.normal(size=3),I)+pd(10**rng.uniform(-1.75,1.75)*rng.normal(size=3),U)
        r=rng.uniform(.003,1.) if j%2 else 1-1.e-8
        B=I/3-H*r/(3*np.linalg.eigvalsh(H)[0])
        D=pd(rng.normal(size=3),I)
        F=pd(rng.normal(size=3),U)
        L.append(test(B,D,F))
    print('trials',len(L),'largest smaller/larger ratio',np.max(L,axis=0)[:2],
          'least selected basic coefficient',np.min(L,axis=0)[2])
    # Set p almost uniform and take a large R peak. One orientation
    # need not have b W(p)/a <= 2/3.
    B=I/3+np.diag([.001,0.,-.001])+.9*(proj(U[:,0])-I/3)
    print('failed one-sided shortcut',test(B,D,F))
if __name__=='__main__':run()
