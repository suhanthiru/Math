"""Information transfer to binary measurements. Exact leading minors in
Z[sqrt(-3)] and all entropy differences checked at two precisions."""
from check_score_example import matrix as base, scale
from check_peak_example import minor
from check_covariance import conj
from interval_gram import require,acb,acb_mat,arb,ctx,entropy,contribution

def matrix(pt=1):
    v=base(pt)
    w=[0,1,-1]
    for i in range(6):
        a,k=divmod(i,3)
        for j in range(6):
            b,l=divmod(j,3)
            u=int(k==0)*w[l]+int(l==0)*w[k]
            d=int(k==l)*w[k]
            x=int(a!=b)
            r,s=v[i][j]
            v[i][j]=(r+(32*x+12*(1-x))*u+6*(1-2*a)*(1-x)*d,s)
    return v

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
        require(all(abs(p[i]-p[j])>0 and abs(e[i]-e[j])>0
                    for i in range(3) for j in range(i)), 'three distinct columns')
        print('setting',setting,'column masses',p,'biases',e)
    def cost(H):
        N=basis(1,0)
        N=N.conjugate().transpose()*H*N/2
        P=acb_mat([[N[i,j] for j in range(3)]for i in range(3)])
        T=acb_mat([[N[3+i,3+j] for j in range(3)]for i in range(3)])
        p=P.trace().real
        def ent(V):
            if H is M:
                return entropy(V)
            # On the reflected state split the 2 by 2 even block
            # and 1 by 1 odd block before enclosing eigenvalues.
            t=arb(2).sqrt()/2
            D=acb_mat([[1,0,0],[0,t,t],[0,t,-t]])
            A=D.transpose()*V*D
            require(A[2,0].contains(0) and A[2,1].contains(0),'parity')
            W=acb_mat([[A[i,j] for j in range(2)]for i in range(2)])
            return sum(contribution(x.real) for x in W.eig(algorithm='rump',multiple=True))+contribution(A[2,2].real)
        return ent(P+T)-p*ent(P/p)-(1-p)*ent(T/(1-p))
    def tables(H):
        D=basis(1,1)
        return measured(H),measured(D.conjugate().transpose()*H*D/6)
    S=acb_mat([[int(i//3==j//3 and (i+j)%3==0)for j in range(6)]for i in range(6)])
    N=(M+S*M*S)/2
    q,r=tables(M)
    b,d=tables(N)
    print('lost on X and measured tables',cost(M)-cost(N),q-b,r-d)
    delta=cost(M)-cost(N)-(q-b)-(r-d)
    require(arb(351)/10**8<delta and delta<arb(352)/10**8,'compression margin')
    for a,y in zip([44788,9518,148],[cost(M)-cost(N),r-d,q-b]):
        require(arb(a)/10**10<y and y<arb(a+1)/10**10,'loss bracket')
    require(abs(cost(N)-d)<arb(2)**-90,'output loss')
    for i in range(3):
        for j in range(3):
            hx=N[i,j+3]+N[i+3,j]
            require(abs(hx-arb(511)/8192)<arb(2)**-90,'output tangent')
    print('remaining margin',delta)
    total=measured(M)+measured(rotate(1,1))
    g=HA+HB-entropy(M)-total
    print('gap',g)
    for e in (0,1):
        t=B(rotate(e,1-e))-total
        require(-arb(12)/1000000<t and t<-arb(7)/1000000,'crossed')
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
