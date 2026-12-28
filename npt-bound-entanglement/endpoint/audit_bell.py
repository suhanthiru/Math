"""Independent modular cross-check of the Bell-certificate identities.

No search, conversion, or original verifier module is imported. This
rewrites the contractions by equality of paired digits, opens both
triangles of each Gram term, and averages over full symmetry groups.
The modular checks are secondary to the exact rational verifier.
"""
import numpy as np
from functools import cache
from itertools import permutations,product,combinations_with_replacement
from math import prod
from fractions import Fraction
from pathlib import Path
import json,time

S=list(permutations(range(4)))
T=list(permutations(range(3)))
D=[[tuple(int(t) for t in x) for x in S]]
L=['aabb','aaab','aaaa','abbB aabA','aabB aaaA','aaaB','bbBB abAB aaAA','abBB aaAB','aaBB']
spectators=['aa','ab','aA bB','aB']
keys=[(u,v) for w in spectators for i,u in enumerate(w.split()) for v in w.split()[i:]]
MAT=[[S.index(tuple(p[q[i]] for i in range(4))) for q in S] for p in S]
MAT=np.array(MAT)
IV=np.argsort(MAT,axis=1)[:,0]
start=time.perf_counter()


@cache
def wiring(i,j):
    a,b=[],[]
    for n,x in enumerate(i+j):
        plus=(n<4)^(x.isupper())
        (a if plus else b).append(('ab'.index(x.lower()),n))
    assert [x for x,_ in sorted(a)]==[x for x,_ in sorted(b)]
    f=sum(1-x for x,t in a)
    if f<2:
        a=[(1-x,t) for x,t in a]
        b=[(1-x,t) for x,t in b]
        f=4-f
    return f,[t for x,t in sorted(a)],[t for x,t in sorted(b)]


@cache
def delta(n,i='aaaa',j='aaaa'):
    f,r,s=wiring(i,j)
    digits=np.indices((n,)*8,dtype=np.int8).reshape(8,-1)
    V=np.array([np.all(digits[[r[k] for k in p]]==digits[s],axis=0) for p in S])
    return V.reshape(24,n**4,n**4).astype(np.int64)


def marginal(n,r):
    p=delta(n)
    A=[]
    for t in T:
        d=[0,1,2,3]
        sel=[i for i in d if i!=r]
        for u,v in enumerate(t):
            d[sel[u]]=sel[v]
        A.append((p*p[S.index(tuple(d))]).sum(axis=(1,2)))
    return np.array(A).T


def apply(M,X,p):
    # Number of summed entries <= 24, values kept as residues.
    for a,U in enumerate(M):
        Y=np.swapaxes(X,0,a)
        Z=(np.asarray(U,dtype=np.int64)@Y.reshape(Y.shape[0],-1))%p
        X=np.swapaxes(Z.reshape((len(U),)+Y.shape[1:]),0,a)
    return X


def modmat(A,p):
    A=np.array(A,dtype=np.int64)%p
    return A@A.T%p


def ordinary(data,k,g,A,p):
    words=L[g].split()
    c=sum(x.isupper() for x in words[0])
    tables=[]
    for n in [3]*k+[2]:
        J=[data['J_%d_%d_%d'%(n,c,t)] for t in range(10) if 'J_%d_%d_%d'%(n,c,t) in data]
        ends=np.cumsum([0]+[X.shape[1]**2 for X in J])
        tables.append((J,ends))
    z={}
    for name in data:
        if name.startswith('G_%d_'%g):
            d=tuple(map(int,name.split('_')[2:]))
            X=modmat(data[name],p)
            w=len(words)
            z[d]=X.reshape(w,len(X)//w,w,len(X)//w)
    for a,u in enumerate(words):
        for b,v in enumerate(words):
            B=np.zeros(tuple(t[-1][-1] for t in tables),dtype=np.int64)
            for d,X in z.items():
                sizes=tuple(t[0][x].shape[1] for x,t in zip(d,tables))
                sl=tuple(slice(t[1][x],t[1][x+1]) for x,t in zip(d,tables))
                ix=np.indices(tuple(v1**2 for v1 in sizes)).reshape(k+1,-1)
                r,s=0,0
                for row,h in zip(ix,sizes):
                    r=h*r+row//h
                    s=h*s+row%h
                B[sl]=X[a,r,b,s].reshape(B[sl].shape)
            maps=[]
            for J,e in tables:
                n=2 if len(J[0])==16 else 3
                V=delta(n,u,v)
                Y=np.concatenate([np.kron(X,X) for X in J],axis=1)
                maps.append(V.reshape(24,-1)@Y%p)
            A[wiring(u,v)[0]]+=apply(maps,B,p)
    for f in A:
        A[f]%=p


def tensor(M,p):
    A=M[0]%p
    for b in M[1:]:
        A=A[...,None]*(b%p)%p
    return A


I=np.eye(9,dtype=np.int64)
F=I[[3*(i%3)+i//3 for i in range(9)]]
q=np.zeros(9,dtype=np.int64);q[::4]=1
W=I*2-F
trip=np.eye(4,dtype=np.int64)[[0,1,3]]
trip[1,2]=1
sing=np.array([0,1,-1,0],dtype=np.int64)


@cache
def maps(u,v):
    f=wiring('ab'+u,'ab'+v)[0]
    M=delta(3,'ab'+u,'ab'+v).reshape(24,-1)
    sample=[np.outer(q,q),3*I-np.outer(q,q)] if u[1].isupper() else [I+F,I-F]
    P=[M@np.kron(W,E).ravel() for E in sample+[W]]
    Q=delta(2,'ab'+u,'ab'+v)
    return f,P,Q


def lift(Q,both):
    # Direct contraction, without building the four-index linear map.
    V=Q.copy()
    for axis in range(1+int(both)):
        R=np.eye(4,dtype=np.int64)
        U=np.kron(trip,R) if axis==0 else np.kron(np.eye(3,dtype=np.int64),trip)
        B=np.kron(sing[None,:],R) if axis==0 else np.kron(np.eye(3,dtype=np.int64),sing[None,:])
        Y=(B@V)@B.T
        D=trip@trip.T
        G=np.array([np.kron(D,Z) if axis==0 else np.kron(Z,D) for Z in Y])
        V=2*((U@V)@U.T)-3*G
    return V


def channels(data,k,A,p):
    for h in range(4*(k+1)+1):
        if 'L_%d'%h not in data:
            continue
        M=modmat(data['L_%d'%h],p)
        j,y=divmod(h,k+1)
        words=spectators[j].split() if j<4 else ['ab']
        d=len(M)//len(words)
        for a,u in enumerate(words):
            for b,v in enumerate(words):
                f,G,Q=maps(u,v)
                Z=lift(Q,j==4)
                U=Z.reshape(24,-1)@M[a*d:(a+1)*d,b*d:(b+1)*d].ravel()
                P=[G[2]]*k if j==4 else [G[0]]*y+[G[1]]*(k-y)
                A[f]+=tensor(P+[U],p)
    for j,w in enumerate(data['norm']):
        a,y=divmod(j,k+1)
        u,v=keys[a] if a<len(keys) else ('ab','ab')
        f,G,Q=maps(u,v)
        T=Q.reshape(24,2,2,4,2,2,4)
        E=[]
        for q1,q2 in [(2,5),(1,4)]:
            H=np.trace(T,axis1=q1,axis2=q2)
            E.extend([H[:,0,:,1,:],H[:,1,:,0,:],H[:,0,:,0,:]-H[:,1,:,1,:]])
        vals=np.array([int(s)%p for s in w])
        z=vals@np.array(E).transpose(0,2,3,1).reshape(-1,24)
        P=[G[2]]*k if a==len(keys) else [G[0]]*y+[G[1]]*(k-y)
        A[f]+=tensor(P+[z],p)
    t=iter(data['marg'])
    for f in (2,3):
        Y=np.zeros((6,)*(k+1),dtype=np.int64)
        for a,b in product(combinations_with_replacement(range(6),k),range(6)):
            Y[a+(b,)]=int(next(t))%p
        for r,j,sign in [(3,f,1),(0,f+1,-1)]:
            A[j]+=sign*apply([marginal(3,r)]*k+[marginal(2,r)],Y,p)
    A[3]+=pow(2,80,p)*tensor([np.trace(delta(n),axis1=1,axis2=2) for n in [3]*k+[2]],p)
    for f in A:
        A[f]%=p


def sym(A,k,f,p):
    t=0
    n=0
    for a in permutations(range(k)):
        t=t+A.transpose(a+(k,))
        n+=1
    A=t*pow(n,-1,p)%p
    A=(A+A[np.ix_(*([IV]*(k+1)))])*pow(2,-1,p)%p
    H=[i for i,r in enumerate(S) if all((j<f)==(r[j]<f) for j in range(4))]
    if f==2:
        v=S.index((2,3,0,1))
        a=MAT[v,MAT[:,v]]
        A=(A+A[np.ix_(*([a]*(k+1)))])*pow(2,-1,p)%p
    for L0 in (MAT,MAT.T):
        T=sum(A[np.ix_(*([L0[i]]*(k+1)))] for i in H)
        A=T*pow(len(H),-1,p)%p
    return A


def inv(n,p):
    V=delta(n).reshape(24,-1)
    G=V@V.T
    vals=[360,120,72,24] if n==3 else [120,24,12]
    I=np.eye(24,dtype=np.int64)
    X=I*0
    for v in vals:
        Z=G*pow(v,-1,p)%p
        for w in vals:
            if w!=v:
                Z=Z@(G-w*I)%p*pow(v-w,-1,p)%p
        X=(X+Z*pow(v,-1,p))%p
    assert np.array_equal(G@X%p@G%p,G%p)
    assert np.array_equal(X@G%p@X%p,X)
    assert np.array_equal(X,X.T) and np.array_equal(X@G%p,G@X%p)
    return X


def verify(k,p):
    assert p<200000
    F0=Path('bell%d'%k)
    Q=json.loads(F0.with_suffix('.json').read_text())
    data=dict(np.load(F0.with_suffix('.npz'),allow_pickle=False))
    A={f:np.zeros([24]*(k+1),dtype=np.int64) for f in range(2,5)}
    assert max(data[t].shape[-1] for t in data if t.startswith(('G_','L_')))<10000
    for g in range(9):
        ordinary(data,k,g,A,p)
    channels(data,k,A,p)
    out=[]
    for f,T0 in A.items():
        T=sym(T0,k,f,p)
        V=apply([inv(3,p)]*k+[inv(2,p)],T,p)
        d=(int(T.ravel()@V.ravel())*pow(2,-160,p))%p
        ex=Fraction(Q['squared_error'][str(f)])
        assert d==ex.numerator*pow(ex.denominator,-1,p)%p,(k,p,f,d)
        out.append(d)
    print('verified independently mod',p,'sites',k,'residues',out,'seconds',round(time.perf_counter()-start,2),flush=True)


if __name__=='__main__':
    for k in (2,3):
        for p in (10007,104729,131071):
            verify(k,p)
