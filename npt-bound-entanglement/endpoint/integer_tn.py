"""Verify a three-copy singular-value bound by exact integer arithmetic.

Only numpy and python-flint are needed. No optimization code is used.
The derivation, including why the orbit tests suffice, is in trace-bound.md.
"""
from itertools import combinations_with_replacement, product
from pathlib import Path
from math import prod
from fractions import Fraction
import hashlib
import sys
import flint
import numpy as np
import integer_bell as ib
from integer_bell import log


def coefficients(data):
    u,v=map(int,data['s'])
    D=int(str(data['denom']),16)
    B=int(str(data['base']),16)
    assert 0<u<=v and D>0 and B>0
    z=[int(x,16)*(v*D) for x in data['y']]
    assert len(data['piv'])==len(data['corr'])
    for i,a in zip(data['piv'],data['corr']):
        assert 0<=int(i)<len(z)
        z[int(i)]+=int(a,16)
    return z,B*v*D,u,v


def posmat(x,r,den):
    # Symmetric integer numerator, lower triangle listed row-first.
    ii,jj=np.tril_indices(r)
    H=np.empty((r,r),dtype=object)
    H[ii,jj]=H[jj,ii]=x
    P=flint.fmpz_mat(H.tolist())
    # Removing r I absorbs a symmetric rounding perturbation of norm < r.
    A=(H*(1<<64))//den
    for i in range(r):A[i,i]-=r
    c=flint.fmpz_mat(A.tolist()).charpoly()
    assert all(c[i]*((-1)**(r-i))>0 for i in range(r+1))
    return P


def add(C,f,T,factor=1):
    idx,n=ib.orbits(3,f)
    v=np.zeros(len(n),dtype=object)
    np.add.at(v,idx,T.ravel().astype(object,copy=False))
    C[f]+=factor*v


def target(C,den,u,v):
    # Subtract 8q - (u/v)(2||C||_F^2 - 1).
    j=ib.PER.index((3,1,2,0))
    Q=ib.gram(2)
    A=ib.gram(3)
    add(C,3,ib.product_columns([2*A[0]-A[j]]*3+[Q[j]]),-den)
    add(C,3,ib.product_columns([A[0]]*3+[2*Q[j]-Q[0]]),u*(den//v))


def equations(C,tags,z):
    keys=list(product((2,3),combinations_with_replacement(range(6),3),range(24)))
    assert len(tags)==len(z)
    for f in (2,3):
        H=np.zeros((6,6,6,24),dtype=object)
        for i,t in zip(tags,z):
            assert 0<=int(i)<len(keys)
            g,x,q=keys[int(i)]
            if f==g:H[x+(q,)]+=t
        for a,j,t in [(f,3,1),(f+1,f,-1)]:
            p=tuple(i for i in range(4) if i!=j)+(j,)
            phys=np.array([ib.eq_marginal(3,j,(i,0,0,0))[0] for i in range(6)]).T
            aux=np.array([ib.gram(2)[ib.PER.index(ib.comp(ib.comp(p,q),ib.inverse(p)))]
                          for q in ib.PER]).T
            add(C,a,ib.transform(H,[phys]*3+[aux]),t)


def positive_tests(C,data,R,z,den):
    blocks=[[] for _ in ib.GROUPS]
    l=0
    for index,label in enumerate(data['labels']):
        g,*atom=map(int,label)
        assert 0<=g<len(blocks)
        W=data['W%d'%index]
        assert W.dtype==np.int64 and W.ndim==2 and len(atom)==4
        r=W.shape[1]
        assert r>0
        h=r*(r+1)//2
        P=posmat(z[l:l+h],r,den)
        l+=h
        blocks[g].append((atom,W,P))
    log('strict positive blocks',sum(map(len,blocks)),'entries',l)
    for g,words in enumerate(ib.GROUPS):
        c=sum(s.isupper() for s in words[0])
        axes=[R[3,c]]*3+[R[2,c]]
        for i,u in enumerate(words):
            for j,v in enumerate(words):
                if i>j:continue
                T=np.zeros((23,23,23,14),dtype=object)
                for atom,W,P in blocks[g]:
                    assert all(0<=a<len(r) for r,a in zip(axes,atom))
                    dims=[r[a][0].shape[1] for r,a in zip(axes,atom)]
                    sl=tuple(r[a][1] for r,a in zip(axes,atom))
                    d=prod(dims)
                    assert W.shape[0]==len(words)*d
                    U=flint.fmpz_mat(W[i*d:(i+1)*d].tolist())
                    V=flint.fmpz_mat(W[j*d:(j+1)*d].tolist())
                    Y=U*P*V.transpose()
                    Y=np.array([int(x) for x in Y.entries()],dtype=object)
                    T[sl]+=Y.reshape(dims*2).transpose(0,4,1,5,2,6,3,7).reshape([a*a for a in dims])
                f,idx=ib.rule(u,v)
                A=ib.grammap(R,3,c,idx)
                B=ib.grammap(R,2,c,idx)
                add(C,f,ib.transform(T,[A]*3+[B]),1 if i==j else 2)
                del T
        log('group',g,'blocks',len(blocks[g]))
    return l


def verify(path):
    data=dict(np.load(path,allow_pickle=False))
    log('file',path,'sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    z,den,u,v=coefficients(data)
    log('proposed coefficient',Fraction(u,8*v),'denominator bits',den.bit_length())
    C={f:np.zeros(len(ib.orbits(3,f)[1]),dtype=object) for f in (2,3,4)}
    target(C,den,u,v)
    R=ib.readbases(data)
    n=positive_tests(C,data,R,z,den)
    equations(C,data['eq'],z[n:])
    log('equalities',len(z)-n)
    for f,y in C.items():
        assert all(type(x)==int for x in y)
        log('family',f,'orbits',len(y),'nonzero',np.count_nonzero(y),'peak bits',max(abs(y)).bit_length())
    assert all(not np.any(t) for t in C.values())
    log('verified TN3 coefficient',Fraction(u,8*v))
    return Fraction(u,8*v)


if __name__=='__main__':
    assert __debug__, 'run without -O'
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('tn3.npz'))
