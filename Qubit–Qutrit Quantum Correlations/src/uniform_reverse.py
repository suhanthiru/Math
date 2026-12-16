"""Generate a rational certificate for the reverse Fisher comparison.
Real coordinates of S, D off diagonal, F diagonal. No data files needed.
Run check_uniform_reverse.py and check_uniform_reverse_poly.py for proof.
"""
import numpy as np
import scipy.linalg as la
from itertools import combinations_with_replacement as choose
from functools import lru_cache
from fractions import Fraction as Fr
import cvxpy as cp, time, json, argparse
from math import gcd,lcm
from flint import fmpq_mat,fmpq

def grid(n):
    e=np.eye(n,dtype=np.int64)
    return np.stack([e[i] if i==j else e[i]+e[j] for i,j in choose(range(n),2)])
def hs(W):
    i,j=np.triu_indices(W.shape[1])
    return ((W[:,i]*W[:,j].conj()).real*(1+(i!=j))).astype(np.int64)
def outer(x,y):
    return (x[:,:,None]*y[:,None,:]).reshape(len(x),-1)
def off(x):
    n=len(x)
    Z=np.zeros((n,3,3),complex)
    k=np.arange(3)
    Z[:,(k+1)%3,(k+2)%3]=x
    return Z+Z.conj().transpose(0,2,1)
def tr(A):
    return np.trace(A,axis1=1,axis2=2)
@lru_cache(None)
def algebra():
    S=np.repeat(grid(9),15,axis=0)
    A=np.tile(grid(5),(45,1))
    a=S[:,:3];b=S[:,3:6]+1j*S[:,6:]
    d=(A[:,0]+1j*A[:,1])[:,None];f=A[:,2:]
    # Features
    X=np.c_[d*a,(d*b).conj(),outer(b,f)]
    e=d*b.conj()
    V=np.c_[e.real,outer(a,f)]
    W=e.imag
    S=off(b)+a[:,:,None]*np.eye(3)
    D=off(d)
    F=f[:,:,None]*np.eye(3)
    Y=S@S
    q=Y.diagonal(axis1=1,axis2=2).real.astype(np.int64)
    bsum=sum(Y[:,j,(j+1)%3] for j in range(3))[:,None]
    J=S@(D+F)-(D+F)@S
    skew=np.sum((J*J.conj()).real,axis=(1,2)).astype(np.int64)
    W0=tr(Y@F@F).real.astype(np.int64)
    C=tr(Y@D@F).real.astype(np.int64)
    eq=np.c_[(d*d*bsum).real,(d.conj()*bsum).real*f].astype(np.int64)
    return X,V,W,eq,q,skew-6*C,3*W0,abs(d)**2,f

def layout(lo,hi,major=Fr(7,10)):
    # q0 >= major, lo <= (q1-q2)/(q1+q2) <= hi
    X,V,W,eq,q,r,c,d,f=algebra()
    V=np.delete(V,[3+1,3+2]+([3+5] if hi==1 else []),axis=1)
    if hi==1:X=X[:,:14]
    sizes=[X.shape[1],V.shape[1],3]
    G=[hs(x) for x in (X,V,W)]
    caps=[[major.denominator-major.numerator,-major.numerator,-major.numerator],
          [0,lo.denominator-lo.numerator,-lo.denominator-lo.numerator],
          [0,hi.numerator-hi.denominator,hi.numerator+hi.denominator]]
    if hi==1:caps.pop()
    for j,U in enumerate(caps):
        u=(q@np.array(U))[:,None]
        G.append((u*d).astype(np.int64));sizes.append(1)
        f0=f
        if j==0:f0=f[:,:1]
        elif hi==1:f0=f[:,:2]
        G.append(u*hs(f0));sizes.append(f0.shape[1])
    T=np.column_stack(G+[eq])
    return T,r,c,sizes
def matrix(x,n):
    v=np.zeros((n,n),dtype=x.dtype)
    v[np.triu_indices(n)]=x
    return v+np.triu(v,1).T
def unpack(x,sizes):
    W=[]
    i=0
    for n in sizes:
        j=i+n*(n+1)//2
        W.append(matrix(x[i:j],n))
        i=j
    return W
def trial(lo,hi,major=Fr(7,10),cost=None,show=True,solver='CLARABEL'):
    T,r,c,S=layout(lo,hi,major)
    U,s,V=la.svd(T,full_matrices=True)
    n=sum(s>1.e-8)
    Z=V[n:]
    B=((U[:,:n].T@np.column_stack((r,c)))/s[:n,None]).T@V[:n]
    resid=la.norm(T@B.T-np.column_stack((r,c)))
    if resid>1.e-6:raise ArithmeticError(('span',resid,T.shape,n))
    Mb=unpack(B[0],S);Mc=unpack(B[1],S)
    Mp=[np.stack(x) for x in zip(*[unpack(z,S) for z in Z])]
    x=cp.Variable(len(Z))
    k=cp.Variable();gap=cp.Variable()
    M=[mb+mc*k+cp.reshape(x@G.reshape(len(Z),-1),(t,t),order='C')
                  for t,mb,mc,G in zip(S,Mb,Mc,Mp)]
    constraints=[gap==0] if cost is None else [k==float(cost)]
    constraints+=[v>>gap*np.eye(n) for v,n in zip(M,S)]
    if cost is not None:constraints.append(gap==.01)
    prob=cp.Problem(cp.Minimize(k) if cost is None else cp.Minimize(cp.sum_squares(x)),constraints)
    try:prob.solve(solver=solver)
    except cp.error.SolverError:
        prob.solve(solver='SCS',eps=1.e-6)
    if k.value is None:
        print(lo,hi,'infeasible',prob.status,flush=True);return
    if show:print(lo,hi,major,'r',n,'free',len(Z),prob.status,'k',round(float(k.value),8),'slack',round(float(gap.value),7),flush=True)
    return T,r,c,S,B[0]+B[1]*k.value+x.value@Z

def rational(T,y0,cost,V0,S,approx,precision=100000):
    y=cost.denominator*y0+cost.numerator*V0
    scale=precision*cost.denominator
    a=np.rint(approx*scale).astype(np.int64)
    need=y*precision-T@a
    # Largest independent pivots for a stable affine correction.
    _,R,p=la.qr(T,pivoting=True,mode='economic')
    k=sum(abs(R.diagonal())>1.e-8)
    p=p[:k]
    z=la.qr(T[:,p].T,pivoting=True,mode='economic')[2][:k]
    M=fmpq_mat(T[z][:,p].tolist())
    b=fmpq_mat(need[z,None].tolist())
    v=M.solve(b)
    den=lcm(*(int(v[i,0].q) for i in range(k)))
    a=a.astype(object)*den
    for i,j in enumerate(p):a[j]+=int(den*v[i,0])
    if any(T@a!=y.astype(object)*(den*precision)):raise ArithmeticError('projection')
    scale*=den
    div=gcd(scale,*a)
    scale//=div
    a=a//div
    J=unpack(a,S)
    for P in J:
        if la.eigvalsh(P.astype(float))[0]<0:raise ArithmeticError('projection too coarse')
    return dict(h=scale,blocks=[m.tolist() for m in J],mult=a[-4:].tolist())
def certify(vals,major,cost,precision,output):
    out=[]
    for l,h in zip(vals,vals[1:]):
        res=trial(l,h,major,cost)
        if res is None:raise ArithmeticError('SDP')
        T,r,c,S,x=res
        z=rational(T,r,cost,c,S,x,precision)
        print('denominator',z['h'],'least',round(min(la.eigvalsh(np.array(m,dtype=float))[0]/z['h'] for m in z['blocks']),6))
        out.append(z)
    data=dict(major=[major.numerator,major.denominator],cost=[cost.numerator,cost.denominator],
        edges=[[x.numerator,x.denominator] for x in vals],certs=out)
    with open(output,'w') as f:json.dump(data,f,separators=(',',':'))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='tmp/reverse.json')
    p.add_argument('--precision',type=int,default=20000)
    a=p.parse_args()
    certify([Fr(0),Fr(1,2),Fr(1)],Fr(11,16),Fr(7,2),a.precision,a.out)
