"""Independent checks of the quantitative conditional-plane estimate."""
from itertools import combinations
from math import sqrt,prod
from fractions import Fraction as F
import numpy as np
from check_conditional import frame,project,norm2
from check_single_swap import distribution

def constant(m,w):
    H=[0,1]
    for r in range(2,m+1):
        b=r//2
        H.append(sqrt(3**b*6**(r-b)*10**(m-r))*(H[b]/sqrt(w)+H[r-b]))
    return H[-1]
def qc():
    u=F(25,1152)
    a,b,c=F(67883,10000),F(134165,10000),F(103924,10000)
    assert a*a*u>=1 and b*b>=180 and c*c>=108
    z=c*(a+b*(a+1))
    assert z*z<8*u*7710000
    print('exact n=4 inverse bound at most',z*z/(8*u))
def test(A,dims):
    n=len(dims);m=n-1
    p,bits=distribution(A,dims)
    w=np.array([p[(bits.sum(axis=1)==1)&(bits[:,i]==1)][0]/4 for i in range(n)])
    X=(A/np.sqrt(2)).reshape(dims+(2,))
    err=0.
    def eq(x,y):
        nonlocal err
        err=max(err,abs(x-y))
    def ge(x,y):
        nonlocal err
        err=max(err,y-x)
    M=1<<m
    t=[];R=[]
    for i in range(n):
        dims0=dims[:i]+dims[i+1:]+(2,)
        Z=np.moveaxis(X,i,0).reshape(dims[i],-1)
        s=np.linalg.svd(Z,compute_uv=False)
        t.append(norm2(s[2:]))
        d=np.zeros(M);r=np.zeros(m)
        for comb in combinations(range(dims[i]),3):
            # Alternation at i converted to exterior coordinates.
            Y=np.einsum('i,j,k->ijk',*Z[list(comb)])
            U=(project(Y,1,0,True)*np.sqrt(6)).reshape(dims0*3)
            for j in range(m):
                y=U
                for h in range(m):
                    y=y-project(y,n,h,True) if h==j else project(y,n,h)
                r[j]+=norm2(y)
            Y=U.reshape(dims0[:-1]+(2,)+dims0[:-1]+(2,)+dims0)
            Y=np.take(np.take(Y,1,axis=2*n-1),0,axis=n-1)
            # The third label remains as a trailing index.
            def rec(j,y,mask):
                if j==m:d[mask]+=6*norm2(y);return
                rec(j+1,np.stack([project(y[...,k],m,j) for k in range(2)],axis=-1),mask)
                rec(j+1,(y+y.swapaxes(j,m+j))/2,mask|1<<j)
            rec(0,Y,0)
        R.append(r.sum())
        eq(d[0],0.)
        for j in range(m):eq(d[1<<j],1.5*r[j])
        ge(d[-1],w[i]*t[-1])
        for B in range(1,M):
            for D in range(1,M):
                if B&D:continue
                C=B|D
                K=3**B.bit_count()*6**D.bit_count()*10**(m-C.bit_count())
                ge(sqrt(K)*(sqrt(w[i]*d[D])+sqrt(d[B])),sqrt(w[i]*d[C]))
        if w[i]>1.e-14:ge(R[-1],(2*m/3)*w[i]*t[-1]/constant(m,w[i])**2)
    u=((max(dims)+2)/(4*max(dims)))**(m-1)/8
    ge(sum(R),2*m*n/3*min(t)*u/constant(m,u)**2)
    return min(t),sum(R),err
if __name__=='__main__':
    assert __debug__
    qc()
    count=0;worst=0.
    for dims in [(3,3),(4,3),(3,3,3),(3,4,3),(3,3,3,3),(4,2,3,3)]:
        n=len(dims);N=prod(dims);mine=np.inf
        for h in range(6):
            A=frame(N)
            if h>=2:
                Z=np.ones((1,1));r=h%len(dims)+1
                for d in dims[:r]:Z=np.kron(Z,frame(d))
                Y=np.kron(Z@frame(2**r),frame(prod(dims[r:]),1))
                A=np.linalg.qr(Y+(1.e-3 if h%2 else 0)*A)[0]
            t,R,err=test(A,dims)
            worst=max(worst,err);count+=1
            if t>1.e-14:mine=min(mine,R/t)
        print('dimensions',dims,'least observed ratio',mine if np.isfinite(mine) else 'zero tails',flush=True)
    print('count',count,'max discrepancy',worst,flush=True)
    assert worst<1.e-12
