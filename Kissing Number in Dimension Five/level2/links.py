"""Numerical columns for four-point conditions inside a near-contact set.

Evaluate two orders of each remaining pair. Linkcheck.py uses independent
integer sums with a monomial basis, not these coordinates.
"""
from itertools import combinations,permutations
import numpy as np
from numpy.polynomial.chebyshev import chebvander
from model import Block
from condition import transform_matrix
SPECS={'near':(999/2000,14),'wide':(.48,15),'far':(.46,16)}
EDGES=list(combinations(range(4),2))
def index(a,b):return EDGES.index(tuple(sorted((a,b))))
def shapes(spec,d,start):
    blocks=[]
    for j in range(d+1):
        b=Block(('link',spec,'two',j),list(range(d-j+2+int(j==0))),start)
        blocks.append(b);start=b.end
        for label in ('one','deficit'):
            b=Block(('link',spec,label,j),[0],start)
            blocks.append(b);start+=1
    return blocks
def panels(X,N,spec,d,blocks,ref=False):
    a0,cap=SPECS[spec];m=N-2
    ncol=blocks[-1].end-blocks[0].pos
    Y=np.zeros((len(X),ncol));start=blocks[0].pos
    for x,y in permutations(range(4),2):
        a=X[:,index(x,y)]
        mask=(a>=a0);I=np.flatnonzero(mask)
        if not len(I):continue
        z,w=(t for t in range(4) if t not in (x,y))
        a=a[I]
        p=X[I,index(x,z)];q=X[I,index(x,w)]
        b=X[I,index(y,z)];c=X[I,index(y,w)]
        r=X[I,index(z,w)]
        B=(p>=a0).astype(float);C=(q>=a0).astype(float)
        L=1-a*a
        U=L-p*p-b*b+2*a*p*b
        V=L-q*q-c*c+2*a*q*c
        Z=L*r-p*q-b*c+a*(p*c+q*b)
        pb=chebvander((4*b+1)/3,d);pc=chebvander((4*c+1)/3,d)
        fb=np.column_stack((B*(b>=a0),pb*B[:,None]))
        fc=np.column_stack((C*(c>=a0),pc*C[:,None]))
        P,Q,E=0.,np.ones(len(b)),U*V
        t0=t1=0.;s0=s1=np.ones(len(b))
        for j in range(d+1):
            k=blocks[3*j];sl=slice(k.pos-start,k.end-start)
            f=fb[:,:d-j+2];g=fc[:,:d-j+2]
            if j==0:
                arow=np.full(len(I),1/m)
                f=np.column_stack((arow,f));g=np.column_stack((arow,g))
            # The first coordinate above sums over all m positions.
            # The others are zero outside the chosen cap.
            fi,fj=f[:,k.i],f[:,k.j]
            gi,gj=g[:,k.i],g[:,k.j]
            val=(U[:,None]**j)*(fi*fj)+(V[:,None]**j)*(gi*gj)
            if not ref:val+=(m-1)*Q[:,None]*(fi*gj+gi*fj)
            Y[I,sl]+=val*k.scale*(m/24)
            pos=sl.stop
            # Unnormalized Chebyshev polynomials of the second kind.
            D=(j+1)*L**j
            if ref:
                Y[I,pos]+=D/12;Y[I,pos+1]+=cap*D/12
            else:
                Y[I,pos]+=(2*D+m*(B*s0+C*s1))/24
                Y[I,pos+1]+=((2*(cap-1)-m*(B+C))*D+m*(B*s0*(cap-2-(m-1)*C)+C*s1*(cap-2-(m-1)*B)))/24
            P,Q=Q,((2*j+1)*Z*Q-j*E*P)/(j+1)
            t0,s0=s0,2*(b-a*p)*s0-L*(1-p*p)*t0
            t1,s1=s1,2*(c-a*q)*s1-L*(1-q*q)*t1
    return Y

class LinkRows:
    def __init__(self,X,N,spec,d,blocks,T):
        self.X=X;self.N=N;self.spec=spec;self.d=d;self.blocks=blocks;self.T=T
        self.shape=(len(X),blocks[-1].end-blocks[0].pos)
    def __getitem__(self,sl):
        Y=panels(self.X[sl],self.N,self.spec,self.d,self.blocks)
        for b,T in zip(self.blocks,self.T):
            k=b.pos-self.blocks[0].pos
            s=slice(k,k+b.size)
            Y[:,s]=Y[:,s]@T.T
        return Y
def make(X,N,v,spec,d,start):
    blocks=shapes(spec,d,start)
    A=np.zeros(blocks[-1].end)
    for i in range(0,len(X),3600):
        sl=slice(i,i+3600)
        A[start:]+=v[sl]@panels(X[sl],N,spec,d,blocks,True)
    T=[]
    for b in blocks:
        M=b.mat(A)
        scale=max(1.,abs(M).max())
        L=np.linalg.inv(np.linalg.cholesky(M+scale*1.e-8*np.eye(len(M))))
        T.append(transform_matrix(b,L))
    return LinkRows(X,N,spec,d,blocks,T),blocks,T

if __name__=='__main__':
    import sys,linkcheck
    path=sys.argv[1];d=int(sys.argv[2])
    file=np.load(path);X=file['x4'];v=file['w'];v=v/v.sum()
    for spec in sys.argv[3:]:
        Q,R,H=linkcheck.matrices(path,spec,d)
        blocks=shapes(spec,d,0)
        a=np.zeros(blocks[-1].end)
        for i in range(0,len(X),2200):
            sl=slice(i,i+2200);a+=v[sl]@panels(X[sl],43,spec,d,blocks)
        for j in range(d+1):
            b=blocks[3*j]
            for val,x0 in zip((Q[j],R[j]),a[b.end:b.end+2]):
                if abs(float(val)-42*x0/(j+1))>1.e-8:raise ArithmeticError('link mismatch')
            A=b.mat(a)
            neg=np.linalg.eigvalsh(A)[0]<-1.e-10
            if neg==linkcheck.inertia(H[j])[0]:raise ArithmeticError(('link inertia',j))
        print('PASS link diagnostics',spec,d)
