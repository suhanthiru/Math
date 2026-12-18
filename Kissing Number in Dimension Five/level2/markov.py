"""Enlargement by extrapolation on a segment in the Gram cone.
Use only in conjunction with the verified upper kernel at s=1/2.
All inputs to the extrapolation are diagonal bounds. This is much
sharper than a power-basis estimate on an independent cube.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys,zipfile
import audit,tomar as tm
from flint import fmpq_poly,fmpq
def test(b,*why):
    if not b:raise ValueError(why)
def diag(path):
    with zipfile.ZipFile(tm.DEFAULT) as z:
        b,tags=tm.info(z)
        test(b==256)
        obj=audit.Move(path,tags)
        ps=tm.read_data(14)
        S=0;H=fmpq_poly([])
        T=fmpq_poly([0,1])
        for a,r in sorted({(a,r) for a,r,i,j in ps}):
            M,G=obj.setup(z,'%d_%d'%(a,r))
            test(G==1)
            if a==r==0:y=M[0][0];linear=2*M[0][1]
            L=range(r%2,a-r+1,2);m=len(L)
            d=(20-a-r)//2+1
            start=(r==0)+(a==0)
            test(len(M)==start+m*d)
            for i,j in product(L,repeat=2):
                q=sum(c for c,(i1,i2,i3,i4),e in tm.zone_data(ps,a,r,i,j) if not (i2 or i3))
                if not q:continue
                if i==j==r==0:S+=q*4**a*M[start-1][start-1]
                u=start+L.index(i);v=start+L.index(j)
                B=fmpq_poly([sum(M[u+h*m][v+(k-h)*m] for h in range(d) if 0<=k-h<d) for k in range(2*d-1)])
                H+=B*fmpq(q.numerator,q.denominator)*(2+2*T)**(a-(i+j)//2)*(2-2*T)**(r+(i+j)//2)
    norm=-(S+linear)
    test(norm>0)
    h=(1+Q(1,10**14))/norm
    D=[Q(str(v))*h for v in H.coeffs()]
    test(0<y*h<obj.upper<44 and S>0 and len(D)<=21)
    return y*h,S*h,D,(obj.change+(1<<216))*h

def bern(v,lo,hi):
    n=len(v)-1
    c=[sum(v[j]*comb(j,i)*lo**(j-i) for j in range(i,n+1))*(hi-lo)**i for i in range(n+1)]
    return [sum(c[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
def upper(p,panels=64):
    grid=[Q(3*k,2*panels)-1 for k in range(panels+1)]
    return max(max(bern(p,a,b)) for a,b in zip(grid,grid[1:]))
def taylor(r):
    x,y=1,r
    for i in range(19):x,y=y,2*r*y-x
    return y
def show(*s):print(*s,flush=True)
def main(path,delta=None):
    y,x,P,e=diag(path);z=upper(P)
    test(e>=0 and z>0)
    show('objective singleton pair eta',*[float(t) for t in (y,x,z,e)])
    # Five-site average of a PSD payment matrix. We use its
    # diagonal entries but only the off-diagonal union sums.
    from itertools import combinations
    from flint import fmpq_mat
    labels=[set(I) for k in range(3) for I in combinations(range(5),k)]
    def M(a,b):
        if a==b:return Q((1,850,59000)[len(a)])
        k=len(a|b)
        return Q(comb(44,k),comb(5,k)) if k>=2 else Q(5)
    for n in range(1,17):
        A=fmpq_mat([[fmpq(M(a,b).numerator,M(a,b).denominator) for a in labels[:n]] for b in labels[:n]])
        test(A.det()>0,'leading principal minor',n)
    # Include the known negative singleton cross value.
    T=y+5*850*x+10*(59000-Q(946,10))*z-25*(x+1+Q(1,10**14))
    test(T>0)
    show('weighted bound',float(T),'estimate',float((44-y)*3/(4*400*T)))
    if delta is None:return
    d=Q(delta);r=1+4*d/3
    test(0<d<Q(1,2))
    # Sum of edge contributions is nonnegative on the interpolation
    # segment even though the global Gram matrix need not be PSD.
    v=y+T*(taylor(2*r-1)-1)/2
    test(v<44)
    show('PASS cutoff',Q(1,2)+d,'total upper <',Q(int(v*10**12)+1,10**12),'slack',float(44-v))
if __name__=='__main__':main(*sys.argv[1:])
