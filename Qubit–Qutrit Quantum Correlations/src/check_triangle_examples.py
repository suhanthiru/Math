"""Exact examples for the commutator and diagonal square-root tests.
Construct the states and verify minors over Z[sqrt(-3)]."""
from fractions import Fraction as Q
from functools import reduce
from math import lcm
from check_covariance import mat,mm,adj,diag,conj
from check_peak_example import minor

def example(B,D,scales):
    # D is the diagonal in the statement, B is an integer multiple of beta.
    a,c,e,g,h=scales
    N=sum(B[j][j] for j in range(3))
    d=[-2,1,1]
    f=[-3,1,2]
    U=mat(lambda i,j:[(2,0),(-1,1),(-1,-1)][(i*j)%3])
    F=mm(U,diag(f),adj(U))
    def entry(i,j):
        k,s=divmod(i,3)
        l,t=divmod(j,3)
        u=1-2*k
        b=Q(B[s][t],N)
        z=D[s] if s==t else Q(0)
        if k==l:
            x=(1+Q(u,4))*b+u*z/a
            y=-Q(u,g)
        else:
            x=b/4-z/e
            y=Q(1,c)+Q(u*(d[s]-d[t]),h)
        r,i=F[s][t]
        return (x+y*r/12)/2,y*i/24
    L=reduce(lcm,(r.denominator for i in range(6) for j in range(6) for r in entry(i,j)))
    M=[[tuple(int(x*L) for x in entry(i,j)) for j in range(6)] for i in range(6)]
    T=[[M[i%3+3*(j//3)][j%3+3*(i//3)] for j in range(6)] for i in range(6)]
    assert M==[[conj(r) for r in row] for row in zip(*M)]
    assert sum(M[i][i][0] for i in range(6))==L
    m=[minor(M,i) for i in range(1,7)]
    n=minor(T,6)
    print('scale',L,'minors',m,'PT det',n)
    assert min(m)>0>n
    p=[Q(B[i][i],N) for i in range(3)]
    q=[Q(sum(sum(b) for b in B),3*N)]
    q.extend([(1-q[0])/2]*2)
    for j,(b,m,w) in enumerate([(p,[x/a for x in D],[-x/e for x in D]),
                                 (q,[-Q(x,g) for x in f],[Q(x,c) for x in f])]):
        z=[Q(1,4)+r/s for r,s in zip(m,b)]
        x=[Q(1,4)+r/s for r,s in zip(w,b)]
        zz,xx=(x,z) if j else (z,x)
        mom=sum(a*c*d for a,c,d in zip(b,x,z))
        print(' '.join(' '.join(map(str,x0)) for x0 in [b,zz,xx]),'m',mom)
        assert abs(mom)<Q(1,16)
        v,u,w=sorted(zz)
        assert min(u-v,w-u)<Q(7,10)*max(u-v,w-u)
        assert max(b)<Q(17,25)
        if j==0 and N==24:assert sum(x)==Q(3,4)
    print('purity',Q(sum(x*x for t in B for x in t),N*N))
    return L,m,n

def cases():
    for B,D,k in [
        ([[8,2,2],[2,5,-1],[2,-1,11]],[Q(-2),Q(5,8),Q(11,8)],(12,24,96,96,64)),
        ([[9,2,2],[2,5,-1],[2,-1,10]],[Q(-9,4),Q(1,4),Q(2)],(12,24,96,96,64)),
        ([[37,9,0],[9,10,0],[0,0,16]],[Q(-2),Q(1),Q(1)],(16,24,64,48,54)),
        ]:
        example(B,D,k)

if __name__=='__main__':cases()
