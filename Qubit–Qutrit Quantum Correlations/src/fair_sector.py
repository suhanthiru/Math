"""Symmetry-reduced direct separation tests for one uniform readout.
Numpy and CVXPY are for discovery only. Coordinates are in the Q basis,
using caps or polygons in the complex Fourier moment of the R law.
"""
from fair_sos import *
from functools import lru_cache
import time,argparse
from scipy.linalg import block_diag
b0=np.array([[2,-1,-1],[0,1,-1]])/np.sqrt([[6],[2]])
E=[np.diag(j) for j in b0]
C=D+[I]
T=E+C
def image_y(o):
    return block_diag(b0@o@b0.T,np.eye(3))
def image(o):
    return np.kron(image_y(o),np.kron(I,o))
def split():
    R=image(np.roll(I,1,axis=0))
    S=image(I[[0,2,1]])
    U=np.eye(len(R))
    p=(R+R.T+U)/3
    q=(S+U)/2
    def basis(A):
        l,V=np.linalg.eigh(A);return V[:,l>.5]
    J=basis((U-p)@q)
    return [basis(p@q),basis(p@(U-q)),J,(2*R+U)@J/sqrt(3)]
def symbasis(n,sgn):
    E=np.eye(n)
    return [np.outer(a,b)+sgn*np.outer(b,a) for i,a in enumerate(E) for b in E[i+int(sgn<0):]]
def kron(a,b):
    return np.stack([np.kron(j,k) for j in a for k in b])
def gd(A,B):
    return sym(mul((A@B+B@A)/2))
def target(costF):
    return np.block([[cost(skew(e),skew(f))+
           gd(e,f)*(costF if min(i,j)>=2 else -float(max(i,j)>=2))
             for j,f in enumerate(T)] for i,e in enumerate(T)])
def cap(z,r):
    return sym(mul(off(z)/2-r*I))
@lru_cache(None)
def context():
    mats=split()
    def roll(X):
        Z=[L.T@X@L for L in mats]
        return [Z[0],Z[1],(Z[2]+Z[3])/2]
    def free(P):
        V=roll(P)
        Z=np.concatenate([v.reshape(len(P),-1) for v in V],axis=1)
        _,s,Q=np.linalg.svd(Z,full_matrices=False)
        Q=Q[s>1.e-7]
        res=[]
        for v in V:
            k=len(v[0])**2;res.append(Q[:,:k]);Q=Q[:,k:]
        return res
    B=free(np.vstack([kron(symbasis(5,-1),symbasis(9,-1)),kron(symbasis(5,1),[sym(mul(x)) for x in E])]))
    inds=[np.diag([1,1,0,0,0])]+[block_diag(np.zeros((2,2)),x) for x in symbasis(3,1)]
    pieces=[roll(np.array([np.kron(Y,cap(z,r)) for Y in inds])) for z,r in ((1,0),(1j,0),(0,1))]
    tar=roll(target(0.));v=roll(target(1.)-target(0.))
    return mats,B,pieces,tar,v

def trial(caps=[],fixed=None,solver='CLARABEL',code='',show=True):
    mats,B,pieces,tar,v=context()
    sizes=[len(x) for x in tar]
    b=cp.Variable(len(B[0]))
    k=cp.Variable()
    constraints=[]
    M=[tar[i]+k*v[i]+cp.reshape(b@G,(s,s),order='C') for i,(s,G) in enumerate(zip(sizes,B))]
    def add(z,r,free):
        x=cp.Variable(7)
        if not free:constraints.extend([x[0]>=0,cp.bmat([[2*x[1],x[2],x[3]],[x[2],2*x[4],x[5]],[x[3],x[5],2*x[6]]]) >> 0])
        for i,s in enumerate(sizes):
            G=pieces[0][i]*np.real(z)+pieces[1][i]*np.imag(z)+pieces[2][i]*r
            M[i]=M[i]-cp.reshape(x@G.reshape(7,-1),(s,s),order='C')
    for z,r in caps:add(z,r,False)
    if fixed is not None:
        add(1,np.real(fixed),True)
        add(1j,np.imag(fixed),True)
    constraints.extend([X>>0 for X in M])
    prob=cp.Problem(cp.Minimize(k),constraints)
    try:prob.solve(solver=solver)
    except Exception as ex:
        if show:print('failure',code,ex,flush=True)
        return 100.
    w=float(k.value) if k.value is not None else (100 if prob.value>0 else -100)
    if show:print(code,round(w,6),prob.status,flush=True)
    return w
def box(z,r,h,v):
    return [(1,z-h),(-1,-z-h),(1j,r-v),(-1j,-r-v)]
if __name__=='__main__':
    m,B,p,t,v=context()
    print('dimensions',[a.shape[1] for a in m],len(B[0]),flush=True)
    for r in [.54,.58,.62,.66,.70]:
        for t in [0.,.1,.2,.3,.4,.5,.6,.7,.8]:
            z=np.exp(1j*t)
            if (r*z).imag*sqrt(3)>(1-r*z.real)+.01:continue
            Z=complex(r*z)
            y=[trial([(z,r)],show=False),trial(fixed=Z,show=False)]
            y+=[trial(box(Z.real,Z.imag,a,a),show=False) for a in [.02,.06]]
            print(r,t,np.round(y,5),flush=True)
