"""Cyclic qutrit discrimination. Degree six form via 24 complex coordinates."""
from itertools import combinations_with_replacement as rep
import numpy as np
import scipy.linalg as la
from pathlib import Path

pairs=list(rep(range(3),2)); i,j=np.array(pairs).T
def evaluate(w,d,y):
    d=np.array(d);w=np.array(w);y=complex(y)
    N=np.vdot(w,w).real
    z=y*np.roll(w,1)+y.conjugate()*np.roll(w,-1)
    a=np.vdot(d*w,d*w).real+np.vdot(z,z).real
    c=np.vdot(d*w,z).real
    m,n=np.vdot(w,d*w).real,np.vdot(w,z).real
    r=N*(2*(d@d+6*abs(y)**2)*N*N+4*a*N-7*(m*m+n*n)+24*c*N-6*m*n)
    h=np.array([w[(i+k)%3]*w[(j+k)%3]*w[(i+j+k)%3].conjugate() for k in range(3)])
    v=np.hstack([d[:,None]*h,(np.roll(d,-1)-np.roll(d,1))[:,None]*h/3,
                 y*np.roll(h,1,axis=0),y.conjugate()*np.roll(h,-1,axis=0)])
    return v,r
def kernels():
    b=[]
    for w,d,y in [([1,0,0],[2,-1,-1],0),([1,1,1],[0,0,0],1),([0,1,-1],[2,-1,-1],-1)]:
        v,r=evaluate(w,d,y);assert abs(r)<1.e-6
        b.extend(v.real)
    return la.orth(np.stack(b).T)
def inv():
    a=np.array([pairs.index(tuple(sorted([(-i)%3,(-j)%3]))) for i,j in pairs])
    J=np.eye(6)[a]
    return np.kron(np.array([[1,0,0,0],[0,-1,0,0],[0,0,0,1],[0,0,1,0]]),J)
def generate(m=480):
    rng=np.random.default_rng(33121)
    for vec in rng.integers(-2,3,size=(m,10)):
        w=vec[:3]+1j*vec[3:6]
        a,b,x,y=vec[6:]
        d=[2*a,-a+3*b,-a-3*b]
        v,r=evaluate(w,d,x+1j*y)
        yield (v.conj().T@v).real,r
def solve():
    import cvxpy as cp
    U=kernels()
    B=[]
    for j in [1,-1]:
        B.append(la.null_space(np.vstack((inv()-j*np.eye(24),U.T))))
    G=[]
    for b in B:
        print('block',b.shape)
        for i in range(b.shape[1]):
            for j in range(i+1):
                W=np.outer(b[:,i],b[:,j]);G.append((W+W.T)/2)
    G=np.stack(G)
    M,r=zip(*generate())
    M=np.stack(M).reshape(len(M),-1)@G.reshape(len(G),-1).T
    S=la.norm(M,axis=1).clip(min=1);M=M/S[:,None];r=np.array(r)/S
    U,s,V=la.svd(M,full_matrices=False)
    l=sum(s>1e-7)
    x=(U[:,:l].T@r/s[:l])@V[:l]
    print(len(G),l,la.norm(r-M@x))
    T=V[l:]
    p=cp.Variable(len(T))
    a=cp.Variable()
    H=cp.reshape(G.reshape(len(G),-1).T@(x+T.T@p),(24,24),order='C')
    cons=[b.T@H@b-a*np.eye(b.shape[1])>>0 for b in B]
    prob=cp.Problem(cp.Maximize(a),cons)
    prob.solve(solver='CLARABEL')
    print(prob.status,prob.value)
    A=H.value
    print(la.eigvalsh(A))
    np.save('tmp/tri.npy',A)
if __name__=='__main__':solve()
