"""Two independent integer evaluations at prescribed size.
D_x = number of neighbours with x.z <= -199/256.
The square of the centroid gives the elementary geometric bound D_x <= 4.
Test (4-D_x) times each of two nonnegative local energies.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
from itertools import combinations
from hashlib import sha256
import numpy as np,sys

def require(p,why):
    if not p:raise ArithmeticError(why)

def test(file):
    digest=sha256(Path(file).read_bytes()).hexdigest()
    data=np.load(file,allow_pickle=False)
    N=data['N'].item();X=data['x4'];w=data['w']
    require(N==43 and len(X)==len(w) and X.shape[1]==6,'input')
    require(2*5*199**2>6*256**2,'cap bound')
    def integers(a):
        D=max(float(x).as_integer_ratio()[1] for x in a.flat)
        return D,[int(float(x)*D) for x in a.flat]
    W,w=integers(w);D,v=integers(X)
    require(min(w)>=0 and sum(w)>0,'weights')
    E=tuple(combinations(range(4),2))
    G=[[D]*4 for _ in range(4)]
    m=N-1
    # First evaluate whole-set scores, then invert over all subset sizes.
    A=B=C=F=0
    for h,z in enumerate(w):
        for i,(p,q) in enumerate(E):G[p][q]=G[q][p]=v[6*h+i]
        for l,mult in [(2,(N-3)*(N-4)),(3,-(N-2)*(N-4)),(4,(N-2)*(N-3))]:
            for S in combinations(range(4),l):
                norm=sum(sum(G[i][j] for j in S) for i in S)*D
                for x in S:
                    d=sum(256*G[x][j]<=-199*D for j in S)
                    t=sum(G[x][j] for j in S)
                    b=z*mult*(4-d)
                    A+=b*(t-D)**2
                    B+=b*(norm-t*t)
        # Second evaluation by collecting equal and distinct neighbours
        # in the ordered expansion at one root. The factors n-2 and n-3
        # count all labelled choices after averaging on a quadruple.
        for x in range(4):
            J=[i for i in range(4) if i!=x]
            u=G[x]
            b={a:int(256*u[a]<=-199*D) for a in J}
            for i,j in combinations(J,2):
                k=6-x-i-j
                c=z*2*(m-1)*(4-b[i]-b[j]-(m-2)*b[k])
                C+=c*u[i]*u[j];F+=c*(D*G[i][j]-u[i]*u[j])
                a=z*(8-2*b[k]-(m-1)*(b[i]+b[j]))
                C+=a*u[k]**2;F+=a*(D**2-u[k]**2)
    A,B=[Q(r*comb(N,4),N*(N-2)*(N-3)*sum(w)*D**2) for r in (A,B)]
    C,F=[Q(r*m,24*sum(w)*D**2) for r in (C,F)]
    require((A,B)==(C,F),'two formula comparison')
    print('archive',digest)
    print('mean scalar square',A,float(A))
    print('mean perpendicular energy',B,float(B))
    if digest=='e491edf15dfe591e948c2bbb5290a82f00c1dd7c7cc7631fc7cc5a71e0438968':
        require(Q('-13.89844')<A<Q('-13.89843'),'first interval')
        require(Q('-23.47938')<B<Q('-23.47937'),'second interval')
        print('PASS exact separation by each cap inequality')
    return A,B
if __name__=='__main__':
    for p in sys.argv[1:]:test(p)
