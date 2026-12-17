"""Project a quadratic family of symmetry-reduced floating Gram matrices
onto rational polynomial and kernel identities. The two independent
checkers do not use this generator.
"""
import json,math,argparse
from pathlib import Path
from fractions import Fraction as Fr
import numpy as np
import scipy.linalg as la
from flint import fmpq,fmpq_mat
from front import prepare,directions
from rationalize import bases,num_mat
import check_grid as cg

def primitive(B):
    A=B.reshape(len(B),-1)
    # Select independent entries in lexical order. Column pivoting on a
    # random orbit basis gives needlessly large integer denominators.
    Q=[]
    idx=[]
    W=A.astype(float)
    for i,a in enumerate(W.T):
        v=a.copy()
        for it in range(2):
            if Q:
                R=np.array(Q)
                v-=v@R.T@R
        if la.norm(v)>1.e-7:
            idx.append(i);Q.append(v/la.norm(v))
            if len(Q)==len(W):break
    T=la.solve(W[:,idx],W)
    if np.max(abs(T))>1.e6:raise ValueError('ill conditioned basis')
    T[np.abs(T)<1.e-8]=0
    den=math.lcm(*(Fr(float(t)).limit_denominator(10000).denominator for t in np.unique(np.round(T,10))))
    M=num_mat(T*den,tol=1.e-4)
    assert np.array_equal(A[:,idx]@M,den*A)
    M=np.array([a//math.gcd(*map(int,a)) for a in M])
    print('primitive basis',den,len(B),np.max(abs(M)),np.count_nonzero(M),flush=True)
    return M.reshape(B.shape)

def fit_basis(g):
    diag=primitive(bases(g,True,66))
    off=primitive(bases(g,False,97))
    n=len(diag);m=n+len(off)
    T=np.zeros((m,120,120),dtype=np.int64)
    T[:n,:60,:60]=T[:n,60:,60:]=diag
    T[n:,:60,60:]=off
    T[n:,60:,:60]=off.transpose(0,2,1)
    return T

def identities(T):
    rng=np.random.default_rng(789452)
    rows=[]
    for __ in range(120):
        t=rng.integers(-2,3,9).tolist()
        d,f=[v+[0] for v in rng.integers(-2,3,(2,2)).tolist()]
        S=cg.vec(t)
        H=cg.rot(S)
        x=cg.mon(t,d)
        y=cg.mon(cg.parts(H),f)
        U=cg.field(S,d)
        V=cg.rot(cg.field(H,f),-1)
        tar=cg.dot(S,S)*cg.dot(U,V)-cg.dot(S,U)*cg.dot(S,V)
        L=cg.cost(S,d,1,0)
        A=cg.cost(S,d,0,1)
        rows.append([*((x@T[:,:60,:60])@x).tolist(),A,L,0])
        rows.append([*((x@T[:,:60,60:])@y).tolist(),0,0,-3*tar//4])
        if 3*tar%4:raise ValueError('unexpected denominator')
    return np.array(rows,dtype=np.int64)

def kskew():
    # Annihilated by all the N times commutator squares
    w=[]
    for i in range(3):
        for j in range(i+1,9):
            if j>=3 and i!=j%3:continue
            s=[int(a in (i,j))for a in range(9)]
            w.append(cg.mon(s,[int(a==i) for a in range(3)]))
    K=la.block_diag(*[np.array(w)]*2)
    assert K.shape==(18,120) and np.linalg.matrix_rank(K)==18
    return K

def cast(t):return Fr(str(float(t))).limit_denominator(100000)
def targets(t,weak=None):
    a,b,c=(2,Fr(-1,2),-1) if weak is None else (3*weak[0],3*weak[1],0)
    return [[1+t,a*t*t+b*t+c,t],[1,2*a*t+b,1],[0,a,0]]

def equations(T,g,tar,sharp=True):
    n=len(T)
    Id=identities(T);cols,rhs=Id[:,:n],Id[:,n:]
    A=[];b=[]
    for j,r in enumerate(tar):
        d=math.lcm(*(Fr(x).denominator for x in r))
        x=np.array([int(d*z)for z in r],dtype=np.int64)
        A.append(np.pad(cols*d,((0,0),(n*j,n*(2-j)))))
        b.extend((rhs@x).tolist())
    h,i,p=[num_mat(z[:,0]) for z in directions(g)]
    K=kskew()
    def push(a):
        A.append(a)
        b.extend([0]*len(a))
    def kernel(v):return (T@v).T
    R=(T@K.T).reshape(n,-1).T
    push(np.pad(R,((0,0),(n*2,0))))
    z=np.zeros((120,n),dtype=np.int64)
    if sharp:
        t=Fr(tar[0][2]);H=kernel(t.denominator*h+t.numerator*i)
        I=kernel(t.denominator*i)
        push(np.hstack([H,z,z]))
        push(np.hstack([I,H,z]))
        push(np.hstack([z,I,H]))
    for v in (i,p):
        push(np.hstack([K@z,K@kernel(v),K@z]))
    return np.vstack(A),np.array(b,dtype=np.int64)

def recover(A,b,x,prec):
    W=A.astype(float)
    W/=np.maximum(la.norm(W,axis=1),1.)[:,None]
    # Choose well-conditioned independent rows and pivot columns.
    _,R,rows=la.qr(W.T,mode='economic',pivoting=True)
    r=np.sum(abs(R.diagonal())>1.e-8)
    ix=rows[:r]
    # Favor a lexical ordering within each coefficient to keep the
    # denominator of the rational solution small.
    Q=[]
    piv=[]
    for i,u in enumerate(W[ix].T):
        v=u.copy()
        if Q:
            R=np.array(Q)
            for __ in range(2):v-=v@R.T@R
        if la.norm(v)>1.e-9:
            Q.append(v/la.norm(v))
            piv.append(i)
            if len(piv)==r:break
    if len(piv)!=r:raise ValueError('pivot count')
    free=[j for j in range(len(x)) if j not in piv]
    print('shape and rank',A.shape,r,'residual',la.norm(A@x-b),flush=True)
    sub=A[ix]
    ans=np.rint(prec*x).astype(np.int64)
    Y=np.array([int(z)*prec for z in b[ix]],dtype=object)-sub[:,free].astype(object)@ans[free]
    mat=fmpq_mat(sub[:,piv].tolist())
    y=mat.solve(fmpq_mat([[int(z)]for z in Y]))
    den=math.lcm(*(int(y[j,0].q) for j in range(r)))
    out=ans.astype(object)*den
    for j,k in enumerate(piv):out[k]=int(y[j,0]*den)
    div=int(den*prec)
    assert not np.any(A.astype(object)@out-div*b.astype(object))
    print('rational recovery',div,'error',la.norm(np.array(out/div,float)-x),flush=True)
    return out,div

def split(g):
    # Joint invariant subspaces of the two translation averages and
    # reflections. The final verifier uses only an integer congruence.
    R=[la.block_diag(*g[j])for j in (12,4,2,1)]
    I=np.eye(120)
    V=[(I+a+a@a)/3 for a in R[:2]]+[(I+a)/2 for a in R[2:]]
    pieces=[I]
    for p in V:
        pieces=[b@c for b in pieces for c in [p,I-p]]
    table=[]
    for a in pieces:
        _,r,perm=la.qr(a,pivoting=True)
        n=np.sum(abs(r.diagonal())>1.e-8)
        if n:
            Z=num_mat(576*a[:,perm[:n]]).T
            table.append(np.array([v//math.gcd(*map(int,v)) for v in Z]))
    assert sum(map(len,table))==120
    return table
def create(path,out,prec):
    A=np.load(path)
    S=A['S']
    t=cast(A['start'])
    weak=(cast(A['slope']),cast(A['intercept']))if 'slope'in A else None
    tar=targets(t,weak)
    *_,group=prepare()
    T=fit_basis(group)
    C=T.reshape(len(T),-1).T
    z=la.lstsq(C,S.reshape(3,-1).T)[0].T
    print('basis projection',la.norm(S.reshape(3,-1)-z@C.T),flush=True)
    G,D=recover(*equations(T,group,tar,weak is None),z.ravel(),prec)
    B=(G.reshape(3,-1)@C.T.astype(object)).reshape(3,120,120)
    s=math.gcd(D,*[int(x) for x in B.ravel()])
    D=D//s
    B=B//s
    vv=split(group)
    W=np.vstack(vv).astype(object)
    W0=W@B@W.T
    for val in [0,.01,1,4,10,100,1000]:
        x=np.array((B[0]+val*B[1]+(val*val)*B[2])/D,float)
        print(val,np.round(la.eigvalsh(x)[[0,8,9,10]],7),flush=True)
    print('block sizes',list(map(len,vv)),'denominator',D,flush=True)
    j=0
    for v in vv:
        k=j+len(v)
        W0[:,j:k,j:k]=0
        j=k
    assert not W0.any()
    Z=dict(t=str(t),weak=None if weak is None else list(map(str,weak)),den=D,
           coeff=B[:,:60,:].tolist(),congruence=[v.tolist()for v in vv])
    Path(out).write_text(json.dumps(Z,separators=(',',':'))+'\n',encoding='ascii')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('path')
    p.add_argument('--out',default='tmp/front.json')
    p.add_argument('--prec',type=int,default=1000000)
    o=p.parse_args()
    create(o.path,o.out,o.prec)
