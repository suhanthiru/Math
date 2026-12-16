"""Entangled example for the single commuting score. Check full
rank and partial transpose in Z[sqrt(-3)] and both crossed estimates with
Acb. The gap estimate is an independent diagnostic.
"""
from check_peak_example import minor
from check_covariance import conj
from interval_gram import require,acb,acb_mat,arb,ctx,entropy,contribution

scale=196608
def matrix(pt=1):
    def entry(i,j):
        a,k=divmod(i,3);b,l=divmod(j,3)
        z=(1-2*a)*int(a==b);x=int(a!=b);y=(2*a-1)*x
        w=[0,1,-1];W=w[k]*w[l];D=w[k]*int(k==l)
        B=2*int(k==l)-W
        P=4*int(k==l==0)-B
        F=4-3*B
        G=int(l==0)-int(k==0)
        A=(16*int(a==b)+3*(x+z))*3*B+9*z*P+3*x*F+pt*48*y*G
        return (511*A+96*int(a==b)*W+48*int(a==b)*D,16*(x*w[(k-l)%3]+int(a==b)*int(k*l==2)*(l-k)))
    return [[entry(i,j) for j in range(6)] for i in range(6)]

def cross(A):
    v=arb(3).sqrt()
    M=acb_mat([[acb(r,v*s) for r,s in row] for row in A])/scale
    def basis(f,g):
        w=acb(-1,v)/2
        return acb_mat([[(1-2*a*b if f else int(a==b))*(w**(k*l%3) if g else int(k==l))
               for b in range(2) for l in range(3)] for a in range(2) for k in range(3)])
    def rotate(f,g):
        U=basis(f,g)
        return U.conjugate().transpose()*M*U/((1+f)*(1+2*g))
    def H(p):return sum(contribution(x) for x in p)
    HA=entropy(acb_mat([[sum(M[3*i+t,3*j+t] for t in range(3)) for j in range(2)] for i in range(2)]))
    MB=acb_mat([[M[i,j]+M[i+3,j+3] for j in range(3)] for i in range(3)])
    HB=entropy(MB)
    def measured(N):
        p=[N[j,j].real for j in range(6)]
        return H([sum(p[:3]),sum(p[3:])])+H([p[k]+p[k+3] for k in range(3)])-H(p)
    def B(N):
        # I(A:M)+I(N:B)-I(N:M) for the crossed product basis
        def pinched(n):
            out=arb(0)
            for a in sorted(set(n(j) for j in range(6))):
                u=[i for i in range(6) if n(i)==a]
                P=acb_mat([[N[i,j] for j in u] for i in u])
                h=P.trace().real
                out+=contribution(h)+h*entropy(P/h)
            return out
        return HA+HB-pinched(lambda i:i%3)-pinched(lambda i:i//3)+H([N[i,i].real for i in range(6)])
    for setting,N in enumerate([M,rotate(1,1)]):
        p=[N[k,k].real+N[k+3,k+3].real for k in range(3)]
        e=[(2*N[k,k].real-p[k])/p[k] for k in range(3)]
        for k,sign in enumerate([0,1,-1]):
            r=arb(511)/1024 if not k else (arb(513)+sign*(-arb(1)/3 if setting else 1))/2048
            d=arb(3)/8 if not k else sign*setting/(2048*r)
            require(abs(r-p[k])<arb(2)**-90 and abs(d-e[k])<arb(2)**-90,'laws')
    total=measured(M)+measured(rotate(1,1))
    g=HA+HB-entropy(M)-total
    print('gap',g)
    for e in (0,1):
        t=B(rotate(e,1-e))-total
        require(-arb(2)/100000<t and t<-arb(1)/200000,'crossed')
        print('crossed bound',e,t)
if __name__=='__main__':
    for sign in [1,-1]:
        A=matrix(sign)
        require(A==[[conj(u) for u in row] for row in zip(*A)] and
                sum(A[i][i][0] for i in range(6))==scale,'trace and symmetry')
        minors=[minor(A,i) for i in range(1,7)]
        require(min(minors)>0 if sign==1 else minors[-1]<0,'Sylvester')
        print('PT sign',sign,'minors',minors)
    for prec in [176,288]:
        ctx.prec=prec
        cross(matrix())
