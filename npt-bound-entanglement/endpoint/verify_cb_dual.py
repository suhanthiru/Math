"""Exact dual witness for the two-site matrix Schur interpolation."""
from flint import fmpz_mat
from itertools import product
from pathlib import Path
from math import prod
import json
def mat(n,m,f):return fmpz_mat([[int(f(i,j)) for j in range(m)] for i in range(n)])
def pd(M):
    assert M==M.transpose()
    assert min((-M).charpoly())>0
def verify():
    a,b=json.loads(Path(__file__).with_name('cb-dual.json').read_text())
    A=fmpz_mat(a);B=fmpz_mat(b)
    assert A.nrows()==B.nrows()==64 and A.ncols()==B.ncols()==64
    pd(A);pd(B)
    def diag(i):return mat(16,16,lambda j,k:A[16*i+j,16*i+k]+B[16*i+j,16*i+k])
    Y=diag(0)
    for i in range(1,4):assert diag(i)==Y
    L=B-A
    idx=list(product(range(4),repeat=3))
    def pt(i,j):
        s,a,b=idx[i];t,c,d=idx[j]
        return L[16*s+4*c+b,16*t+4*a+d]
    Z=mat(64,64,pt)
    pd(Z)
    w=list(product(range(2),repeat=2))
    def entry(i,j):
        s,a,b=idx[i]
        return sum(prod(int(x==z and y==l)-g*int(x==y and z==l)
                        for g,x,y,z,l in zip(w[s],w[a],w[b],u,w[j]))
                   for u in [(0,0),(1,1)])
    W=mat(64,4,entry)
    D=mat(4,4,lambda i,j:sum(W[16*s+4*a+i,j] for s in range(4) for a in (0,3)))
    pd(D)
    def pencil(i,j):
        a,b=divmod(i,4);c,d=divmod(j,4)
        return prod(2*int(x==z and y==l)-int(x==l and y==z)
                    for x,y,z,l in zip(w[a],w[b],w[c],w[d]))
    P=mat(16,16,pencil)
    R=W*D.inv()*W.transpose()
    def tr(V):return sum(V[i,i] for i in range(V.nrows()))
    x=tr(Y*P)
    y=tr(Z*R)
    print('three positive definite 64 by 64 matrices, matching diagonal sums')
    print('trace Y P',x,'trace Z R',y,'difference',x-y)
    assert x-y<0
if __name__=='__main__':
    assert __debug__
    verify()
