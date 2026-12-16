"""Two obstructions to trace estimates. The coefficient polynomial is
checked with exact symbolic arithmetic. Values at a finite point of the
first path and the two simpler limits are certified with Arb.
"""
import sympy as sp
from flint import arb,arb_mat,ctx
def symbolic():
    h=sp.Matrix([[0,1],[1,2]])
    k=sp.Matrix([[0,1],[1,-2*sp.sqrt(2)]])
    A=sp.kronecker_product(h,k)
    R=sp.diag(1,-1,-1,1)
    B=R*A*R
    # Preserve only powers through degree 5.
    L=[sp.zeros(4)]+[(-1)**(n-1)*(A**n+B**n)/(2*n) for n in range(1,6)]
    f=[sp.eye(4)]+[sp.zeros(4)]*5
    c=[a.copy() for a in f]
    for m in range(1,6):
        f=[sum((sp.expand(f[n-j]*L[j]/m) for j in range(1,n+1)),sp.zeros(4))
                 for n in range(6)]
        c=[x+y for x,y in zip(c,f)]
    coeff=[sp.simplify(w[0,0]) for w in c]
    print('corner series',coeff)
    if coeff!=[1,0,0,0,0,4*sp.sqrt(2)/45]:raise ArithmeticError('Taylor')
def arb_signs(bits):
    ctx.prec=bits
    # Evaluate the even block of the log of I+t A using eigenprojections.
    def spec(c):
        s=(1+c*c).sqrt()
        for e in (1,-1):
            l=c+e*s
            yield l,arb_mat([[1,l],[l,l*l]])/(1+l*l)
    t=arb(1)/16
    G=arb_mat(2,2)
    for a,P in spec(arb(1)):
        for b,Q in spec(-arb(2).sqrt()):
            x=1+t*a*b
            if not x>0:raise ArithmeticError('spectrum')
            G+=x.log()*arb_mat([[P[i,j]*Q[i,j] for j in (0,1)] for i in (0,1)])
    val=G.exp()[0,0]**2-1
    print(bits,'finite excess',val)
    if not 66<10**8*val<67:raise ArithmeticError('first comparison')
    h=1/arb(2).sqrt()
    c=(arb(2)/3).sqrt()
    g=h*c
    a=(1+h)/2
    p=(1-c)/2
    b0=-a.log()
    b1=((a-p)/(a*(1-p))).log()
    b2=-(1-p).log()
    H=[(b0/3+7*b1/6+b2/2+e*2*g*b1)/(1+e*g) for e in (1,-1)]
    m=[a*(1+e*c)/(1+e*g) for e in (1,-1)]
    n=[(1-p)*(1+e*h)/(1+e*g) for e in (1,-1)]
    two=H[0].exp()*m[0]**2-1
    three=sum(v.exp()*(u*r)**2 for v,u,r in zip(H,m,n))-1
    print(bits,'two-factor limit excess',two,'three-factor limit excess',three)
    if not (38<10**4*two<39 and 390<10**4*three<391):raise ArithmeticError('two limits')
if __name__=='__main__':
    symbolic()
    for bits in (160,256):arb_signs(bits)
