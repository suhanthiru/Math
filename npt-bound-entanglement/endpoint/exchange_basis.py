"""Integer coefficient table for the qutrit stationary exchange comparison."""
import numpy as np
from itertools import combinations,permutations,product
from math import gcd

def T(a):return a.transpose(0,2,1)
def pos(i,j):return np.eye(9,dtype=np.int64)[3*i+j]
def sym(i,j):return pos(i,j)+(pos(j,i) if i!=j else 0)
def anti(i,j):return pos(i,j)-pos(j,i)
def cub(i,j,k):
    return sum(np.outer(pos(a,b),anti((c+1)%3,(c+2)%3)) for a,b,c in sorted(set(permutations((i,j,k)))))
def elements():
    # Each tuple contains the real array parts and the coefficients of i.
    # The diagonal variables here are S,Delta,r,t_0,t_1,t_2.
    def diagonal(f):
        s,d,r=f[:3];t=f[3:]
        m=[s-r+d,s-r-d,2*r]  # twice the weights
        R=0
        for k in range(3):
            i,j=(k+1)%3,(k+2)%3
            c=s-m[k]
            R=R+(2*m[k]-4*sum(t)+4*t[k])*np.outer(pos(k,k),pos(k,k))
            R=R+(c+4*t[k])*np.outer(sym(i,j),sym(i,j))-c*np.outer(anti(i,j),anti(i,j))
        return R
    Z=np.zeros((9,9),dtype=np.int64)
    yield 'diagonal',[(np.array([diagonal(x) for x in np.eye(6,dtype=np.int64)]),np.array([Z]*6))]
    def two(*items):
        A=np.array(items)
        return [(4*(A+T(A)),A*0),(A*0,4*(A-T(A)))]
    def dy(i,j,k,l):return np.outer(sym(i,j),sym(k,l))
    for i,j in combinations(range(3),2):
        k=3-i-j
        A=dy(i,k,j,k)
        yield f'edge{i}{j}',two(dy(i,i,i,j)-A,dy(i,j,j,j)-A)
        yield f'double{i}{j}',two(dy(i,i,j,j))
        yield f'wave{k}',two(dy(k,k,i,j))
        yield f'vedge{i}{j}',two(cub(i,i,k),cub(j,j,k).T)
        yield f'vcube{k}',two(cub(k,k,k))
    a,b=two(cub(0,1,2))
    yield 'vr',[a]
    yield 'vi',[b]

def sample():
    return [z for z in product(range(3),repeat=3) if gcd(*z)==1]

def table():
    items=list(elements())
    n=sum(len(A)*(len(A)+1)//2 for _,[(A,_),*rest] in items)
    assert n==50
    F=np.eye(9,dtype=np.int64).reshape((3,)*4).transpose(1,0,2,3).reshape(9,9)
    p=np.eye(9,dtype=np.int64)+F
    m=p-2*F
    W=np.stack([anti((i+1)%3,(i+2)%3) for i in range(3)],axis=1)
    tests=np.array(sample(),dtype=np.int64)
    blocks=[];names=[]
    C=np.zeros((n,n,n),dtype=np.int64)
    start=end=0
    re=[];im=[]
    for tag,group in items:
        d=len(group[0][0])
        a,b=np.tril_indices(d)
        labels=np.zeros((d,d),dtype=int)
        labels[a,b]=labels[b,a]=np.arange(start,start+len(a));start+=len(a)
        H=np.eye(n,dtype=np.int64)[labels]
        if tag=='diagonal':
            diag=H
            H=H[1:,1:]
        blocks.append(H);names.append(tag)
        for R,I in group:
            re.extend(R);im.extend(I)
            C[:,end:end+d,end:end+d]=np.eye(n,dtype=np.int64)[labels].transpose(2,0,1)
            end+=d
    assert start==end==50
    R,I=np.array(re),np.array(im)
    # Check the eigenbasis equations for 4R on every real parameter.
    for X in [R,I]:
        def part(y):return y.reshape(n,3,3,3,3).trace(axis1=2,axis2=4)
        mu=part(X)
        assert np.max(abs(mu-np.eye(3,dtype=np.int64)*mu))==0
        assert np.array_equal(part(F@X@F),mu)
        assert np.array_equal(part(X@F),2*mu)
    def squared(X):
        A=X.reshape(n,-1)
        return np.einsum('nij,ij->n',C,A@A.T)
    S2=diag[0,0]
    P=2*diag[0,2]-3*diag[2,2]-diag[1,1]
    D16=16*S2-squared(R)-squared(I)
    V256=squared(p@R@m)+squared(p@I@m)
    # Scalar nonnegative quantities. Only products vanishing at the
    # spin on the first two coordinates are needed.
    s,d,r,x,y,z=np.eye(6,dtype=np.int64)
    G=[s,d,s-3*r-d,r,x,y,z,r-z-d+x-y,r-z+d-x+y,r-x-y-2*z]
    for i,v in enumerate(G):
        for j,w in enumerate(G[:i]):
            a=np.einsum('i,ijn,j->n',v,diag,w)
            if a[0]:continue
            blocks.append(a[None,None]);names.append(f'g{i}.{j}')
    # Compress K(x) tensor K(x) to the three exterior columns W.
    # The conjugation symmetry makes the mixed real-imaginary terms zero.
    i,j,k=np.nonzero(C)
    U=W.reshape(3,3,3)
    for x in tests:
        def kc(X):
            B=np.einsum('a,nabcd,c->nbd',x,X.reshape(n,3,3,3,3),x)
            T0=np.einsum('abp,lac,lbd,cdq->lpq',U,B[j],B[k],U)
            M=np.zeros((n,3,3),dtype=np.int64)
            np.add.at(M,i,T0)
            return M
        M=(kc(R)-kc(I)).transpose(1,2,0)
        assert np.array_equal(M,M.transpose(1,0,2))
        blocks.append(M);names.append('minor'+''.join(map(str,x)))
    assert all(np.all(Z[:,:,0]==0) for Z in blocks)
    return (P,D16,V256),names,blocks

def pack(blocks):
    return np.vstack([B[np.tril_indices(len(B))]*np.where(np.tri(len(B),k=-1,dtype=bool)[np.tril_indices(len(B))],2,1)[:,None] for B in blocks])
if __name__=='__main__':
    T,names,blocks=table()
    G=pack(blocks)
    print('blocks',len(blocks),'shape',G.shape,'max entry',abs(G).max(),'rank',np.linalg.matrix_rank(G))
    for t in T:print(t)
