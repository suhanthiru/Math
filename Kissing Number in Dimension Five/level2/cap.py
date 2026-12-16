"""Single-root harmonics multiplied by a cap deficiency.

At each root i write D for the number of neighbours inside a prescribed
angular cap. Assuming the valid pointwise bound D<=M, multiply the
squared norm of a sum of projected harmonic features by (M-D).
This is a four-site linear functional. Search code only.
"""
from itertools import combinations, permutations
import sys, math
import numpy as np
from numpy.polynomial.chebyshev import chebvander
from model import Block
from condition import transform_matrix
from atoms import BASE
from counts import read_table
E=list(combinations(range(4),2))

def around(x):
    def ix(a,b):return E.index(tuple(sorted((a,b))))
    for i in range(4):
        v=[j for j in range(4) if j!=i]
        t=x[:,[ix(i,j) for j in v]]
        d=x[:,[ix(v[1],v[2]),ix(v[0],v[2]),ix(v[0],v[1])]]
        yield t,d

def sphere4(t,u,z,L):
    # Normalization U_k/(k+1) in dimension four.
    a=np.ones_like(t)
    yield a
    if not L:return
    b=z-t*u
    r=b
    yield b
    p=(1-t*t)*(1-u*u)
    for j in range(2,L+1):
        a,b=b,(2*j*r*b-(j-1)*p*a)/(j+1)
        yield b

def local(t,d,N,M,inside,degree,order,step=False):
    alpha=M/(N-1)-inside
    A=chebvander((4*t+1)/3,degree)
    if step:A=np.concatenate([A,inside[:,:,None].astype(float)],axis=2)
    m=A.shape[-1]
    i,j=np.triu_indices(m)
    a=(alpha/math.comb(N-2,2)+(alpha.sum(1,keepdims=True)-alpha)/(N-3))
    c=(alpha+(alpha.sum(1,keepdims=True)-alpha)/(N-3))
    # C[k] is indexed by the omitted member among the three unmarked sites.
    p=np.array([1,2,0]);q=np.array([2,0,1])
    P=1-t*t
    for k,C in enumerate(sphere4(t[:,p],t[:,q],d,order)):
        diag=a*P**k
        h=c*C
        # Left multiply the Gram matrix by the basis in one step.
        R=diag[:,:,None]*A+h[:,p,None]*A[:,q]+h[:,q,None]*A[:,p]
        H=np.einsum('bik,bil->bkl',A,R)
        yield H[:,i,j]

def definitions():
    # cap direction positive => neighbours t>=a. Negative => neighbours t<=a.
    # 128 = exact contacts. 127 is a label, not a dyadic height.
    # See the fixed-size certificate aux15.json and fastbern.py.
    yield 1,.5,14
    yield 1,999/2000,14
    # 122,117 are labels for rational thresholds; see aux16, aux17.
    yield 1,12/25,15
    yield 1,23/50,16
    # negative caps, from elementary centroid bounds or the strict obtuse bound
    for a,M in [(.875,1),(.8203125,2),(.79296875,3),(.77734375,4),(.7109375,5)]:
        yield -1,-a,M

def evaluate(X,N,row,degree=5,order=4,step=False):
    s,a,M=row
    m=degree+int(step)+1
    width=math.comb(m+1,2)
    values=np.zeros((len(X),order+1,width))
    for t,d in around(X):
        for k,h in enumerate(local(t,d,N,M,s*t>=s*a,degree,order,step)):
            values[:,k]+=h
    return values
def diagnostic(X,w,N=43,degree=5,order=4):
    for row in definitions():
        for step in [False,True]:
            H=evaluate(X,N,row,degree,order,step)
            q=w*(math.comb(N,4)/(N*sum(w)))
            n=degree+1+int(step)
            i,j=np.triu_indices(n)
            ms=q@H.transpose(1,0,2)
            A=np.zeros((order+1,n,n))
            A[:,i,j]=A[:,j,i]=ms
            eig=np.linalg.eigvalsh(A)
            print('cap',row,'steps',step,'min eigenvalues',np.round(eig[:,0],5),
                  'first two scalar moments',np.round(A[0,0,:2],6),flush=True)

def blocks(X,N,total,first,w,levels):
    """Fixed-cardinality localizers with harmonic order and radial degree <= total."""
    selected=[q for q in definitions() if int(abs(q[1])*256) in levels]
    if not selected or len(selected)!=len(levels):raise ValueError('unknown cap')
    bks=[];meta=[];n=total+1
    Y=np.empty((len(X),len(selected)*n*math.comb(n+1,2)))
    # Diagonal moment with no indicator as the reference metric.
    t=X.ravel()
    T=chebvander((4*t+1)/3,total)
    z=np.repeat(w,6)*2/math.comb(N-2,2)
    R=[(T.T@(T*(z*(1-t*t)**k)[:,None])) for k in range(n)]
    offset=0
    for row in selected:
        V=evaluate(X,N,row,total,total)
        for k,H in enumerate(R):
            b=Block(('cap',row,k),list(range(n)),first+offset)
            L=np.linalg.inv(np.linalg.cholesky(row[2]*H+1.e-9*np.trace(H)/n*np.eye(n)))
            Y[:,offset:offset+b.size]=(V[:,k]*b.scale)@transform_matrix(b,L).T
            meta.append(((row,k),L));bks.append(b);offset+=b.size
        del V
    return Y,bks,meta

def control():
    # Compare direct harmonic sums and the quadruple expansion on a real subcode.
    vec=np.array([(np.eye(5)[i]+s*np.eye(5)[j])*r for i,j in combinations(range(5),2)
                  for s in (-1,1) for r in (-1,1)])
    ids=np.random.default_rng(19317).choice(len(vec),11,False)
    G=vec[ids]@vec[ids].T/2
    N=len(ids)
    X=np.array([[G[i,j] for i,j in combinations(I,2)] for I in combinations(range(N),4)])
    worst=0.
    for s,a,M in definitions():
        for step in [False,True]:
            got=evaluate(X,N,(s,a,M),4,4,step).sum(0)
            want=np.zeros_like(got)
            for root in range(N):
                J=np.delete(np.arange(N),root)
                t=G[root,J]
                A=chebvander((4*t+1)/3,4)
                caps=s*t>=s*a
                if step:A=np.column_stack([A,caps])
                for k,Q in enumerate(sphere4(t[:,None]+t[None,:]*0,t[None,:],G[np.ix_(J,J)],4)):
                    want[k]+=(M-caps.sum())*(A.T@Q@A)[np.triu_indices(A.shape[1])]
            worst=max(worst,np.max(abs(got-want)))
    if worst>1.e-7:raise ValueError(worst)
    print('PASS',10*len(list(definitions())),'star localizer blocks on a genuine code. max error',worst)
if __name__=='__main__':
    control()
    for src in sys.argv[1:]:
        print(src)
        diagnostic(*read_table(src))
