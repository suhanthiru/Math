"""Integer replay of single-root cap-deficiency matrices in a monomial basis.
This verifier never uses the projected kernels from the two-root solver.
"""
import sys,hashlib,itertools as it
import numpy as np
from math import comb
from fractions import Fraction as Q
from pathlib import Path

def failif(b,why):
    if b:raise ArithmeticError(why)
def positive(H):
    H=[list(row) for row in H]
    piv=[]
    for i,row in enumerate(H):
        p=row[i];piv.append(p)
        if p<=0:break
        for j in range(i+1,len(H)):
            c=Q(H[j][i],p)
            for k in range(i+1,len(H)):H[j][k]-=c*row[k]
    return piv
def bound(a):
    # Except labels 127,122,117 the numbers are absolute heights times 256.
    # Positive caps use aux15, aux16, aux17 and interpol.py. The rest use
    # the elementary sum-of-vectors or strictly obtuse set argument.
    if a in (127,128):
        r=Q(999,2000)
        failif((Q(1,2)-r*r)/(1-r*r)>Q(1669,5000),'near-contact projection')
        return 14
    if a in (122,117):
        r,s,M={122:(Q(12,25),Q(351,1000),15),117:(Q(23,50),Q(183,500),16)}[a]
        failif(r<=Q(1,4) or (Q(1,2)-r*r)/(1-r*r)>s,'positive cap projection')
        return M
    failif(a not in (182,199,203,210,224),'unknown cap')
    if a==182:
        failif(2*a*a<=256**2,'projection not strictly obtuse')
        return 5
    for r in range(1,5):
        if (r+1)*2*a*a>(r+2)*256**2:return r
    raise ArithmeticError('cap')
def dyadic(A):
    failif(A.dtype!=np.float64,'use binary64 input')
    D=max(float(z).as_integer_ratio()[1] for z in A.flat)
    return D,[int(float(z)*D) for z in A.flat]

def assemble(X,w,N,d,a):
    m=N-1;M=bound(a)
    D,t=dyadic(X);Z,b=dyadic(w)
    failif(min(b)<0 or sum(b)<=0 or X.shape!=(len(w),6),'input weights')
    if a==127:
        def cap(u):return int(2000*u>=999*D)
    elif a==122:
        def cap(u):return int(25*u>=12*D)
    elif a==117:
        def cap(u):return int(50*u>=23*D)
    elif a==128:
        def cap(u):return int(256*u>=a*D)
    else:
        def cap(u):return int(256*u<=-a*D)
    # Use different slot order from the solver. The four-site row is given
    # by the symmetric Gram matrix G scaled by the common denominator D.
    n=d+1;E=list(it.combinations(range(4),2))
    H=[[[0]*n for _ in range(n)] for k in range(n)]
    G=[[D]*4 for j in range(4)]
    cells=list(it.combinations_with_replacement(range(n),2))
    orders=[(r,i,j,6-r-i-j) for r in range(4)
            for i,j in it.combinations([x for x in range(4) if x!=r],2)]
    F={u:[u**i*D**(d-i) for i in range(n)] for u in set(t)}
    P={u:[(k+1)*(D**2-u**2)**k for k in range(n)] for u in F}
    labels={u:cap(u) for u in F}
    for h,z in enumerate(b):
        for l,(i,j) in enumerate(E):G[i][j]=G[j][i]=t[6*h+l]
        for r,i,j,l in orders:
            x,y,u=G[r][i],G[r][j],G[r][l]
            p,q,t0=labels[x],labels[y],labels[u]
            # Factors from enumerating all ordered triples of neighbours.
            diag=z*(2*M-2*t0-(m-1)*(p+q))
            cross=z*(m-1)*(M-p-q-(m-2)*t0)
            # Solid Chebyshev U_k in four dimensions, no divisions.
            c=2*(D*G[i][j]-x*y);s=(D*D-x*x)*(D*D-y*y)
            K=[1,c]
            for k in range(2,n):K.append(c*K[-1]-s*K[-2])
            fv,gv,hv=F[x],F[y],F[u]
            A=[diag*b0 for b0 in P[u]]
            B=[cross*b0 for b0 in K]
            for i0,j0 in cells:
                r1=hv[i0]*hv[j0];r2=fv[i0]*gv[j0]+gv[i0]*fv[j0]
                for k in range(n):H[k][i0][j0]+=r1*A[k]+r2*B[k]
    out=[]
    for k,B in enumerate(H):
        norm=Q(m,24*sum(b)*D**(2*d+2*k)*(k+1))
        for i,j in cells:B[i][j]=B[j][i]=norm*B[i][j]
        out.append(B)
    return out
def check(path,d,levels,expect='pass'):
    print('archive sha256',hashlib.sha256(Path(path).read_bytes()).hexdigest())
    f=np.load(path,allow_pickle=False)
    N=f['N'].item()
    failif(N!=43 or type(N) is not int,'cardinality')
    for a in levels:
        R=assemble(f['x4'],f['w'],N,d,a)
        if expect=='near':
            failif(a!=127 or R[1][0][0]>=0,'projected near-contact control')
            print('PASS projected near-contact rejection',R[1][0][0],flush=True)
            return
        if expect=='reject':
            failif(a!=199 or d<1,'negative control')
            failif(not Q('-13.89844')<R[0][1][1]<Q('-13.89843'),'scalar control')
            failif(not Q('-23.47938')<R[1][0][0]<Q('-23.47937'),'projection control')
            print('PASS cap 199 negative control, matching both independent signs',float(R[0][1][1]),float(R[1][0][0]))
            return
        for k,H in enumerate(R):
            p=positive(H)
            print('cap',a,'harmonic',k,'minimum pivot',float(min(p)),flush=True)
            failif(len(p)!=d+1 or min(p)<=0,'not positive definite')
    print('PASS single-root tests',d,levels)
if __name__=='__main__':
    check(sys.argv[1],int(sys.argv[2]),list(map(int,sys.argv[3].split(','))),*sys.argv[4:])
