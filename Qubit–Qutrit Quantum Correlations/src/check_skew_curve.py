"""Exact integer and ball checks for the noncommuting observable.
The matrix is in the Gaussian integers, with trace 58.
"""
from fractions import Fraction as Q
from itertools import permutations
from flint import arb,acb,acb_mat,ctx
from interval_gram import contribution,entropy,require

def example():
    b=[1,2j,1+1j]
    A=[[2,1],[1,1]]
    w=[0,2,0,0,0,-1]
    def entry(i,j):
        a,k=divmod(i,3);d,l=divmod(j,3)
        return int(i==j)+2*A[a][d]*b[k]*b[l].conjugate()+2*w[i]*w[j]
    M=[[entry(i,j) for j in range(6)] for i in range(6)]
    return M

def minors(M):
    out=[]
    for n in range(1,7):
        total=0;imaginary=0
        for p in permutations(range(n)):
            sign=(-1)**sum(v<u for i,u in enumerate(p) for v in p[i+1:])
            x,y=sign,0
            for i,j in enumerate(p):
                a,b=int(M[i][j].real),int(M[i][j].imag)
                x,y=a*x-b*y,b*x+a*y
            imaginary+=y
            total+=x
        require(imaginary==0,'real determinant')
        out.append(total)
    return out
def rational(M):
    expect=[5,61,133,275,843,1517]
    T=[[M[i%3+3*(j//3)][j%3+3*(i//3)] for j in range(6)] for i in range(6)]
    require(sum(M[i][i] for i in range(6))==58,'trace')
    require(all(M[i][j]==M[j][i].conjugate() for i in range(6) for j in range(6)),'Hermitian')
    require(minors(M)==expect and minors(T)[-1]==-4851,'minors')
    B=[[M[i][j]+M[i+3][j+3] for j in range(3)] for i in range(3)]
    q=[int(B[i][i].real) for i in range(3)]
    d=[Q(int((M[i][i]-M[i+3][i+3]).real),q[i]) for i in range(3)]
    require(q==[8,34,16] and d==[Q(a,136) for a in (34,64,17)],'Q score')
    def sqnorm(z):return int(z.real)**2+int(z.imag)**2
    def form(W):
        return sum(W(i,j)*(d[i]-d[j])**2 for i in range(3) for j in range(i))
    u=form(lambda i,j:sqnorm(B[i][j]))/(3*form(lambda i,j:q[i]*q[j]))
    require(u==Q(10925,61812) and u>Q(4,25),'lower bound')
    k=Q(43,200);r=Q(4,25)
    require(3*r-k*(1+r)>0 and (3*r-k*(1+r))**2>8*k*k*r*(1-r),'strict scalar comparison')
    print('leading minors',minors(M),'partial transpose',minors(T),'lower bound',u)

def intervals(M,prec):
    ctx.prec=prec
    T=acb_mat([[acb(int(t.real),int(t.imag)) for t in r] for r in M])/58
    a=acb_mat([[sum(T[3*i+k,3*j+k] for k in range(3)) for j in range(2)] for i in range(2)])
    b=acb_mat([[T[i,j]+T[i+3,j+3] for j in range(3)] for i in range(3)])
    R=acb(-1,arb(3).sqrt())/2
    # Resolve the triple eigenvalue 1/58 algebraically.
    u=[acb(1),acb(0,2),acb(1,1)]
    P=acb_mat([u+u,u+[0]*3,[0,2,0,0,0,-1]]).transpose()
    def eye(n):return acb_mat([[int(i==j) for j in range(n)] for i in range(n)])
    R0=P.transpose().conjugate()
    require(eye(6)+2*P*R0==acb_mat([[acb(int(t.real),int(t.imag)) for t in row] for row in M]),'Gram shift')
    G=eye(3)+2*R0*P
    q0=arb(55)/58
    joint=q0*entropy(G/55)+contribution(q0)+3*contribution(arb(1)/58)
    info=entropy(a)+entropy(b)-joint
    for mode in (0,1):
        def bases(i,j):
            c,k=divmod(i,3);d,l=divmod(j,3)
            return (1-2*c*d)*R**(k*l%3) if mode else int(i==j)
        U=acb_mat([[bases(i,j) for j in range(6)] for i in range(6)])
        Y=U.transpose().conjugate()*T*U/(6 if mode else 1)
        p=[Y[i,i].real for i in range(6)]
        q=[p[k]+p[k+3] for k in range(3)]
        A=[sum(p[:3]),sum(p[3:])]
        require(abs(A[0]-A[1]-arb(14 if mode else 10)/29)<arb(2)**-90,'Alice bias')
        D=[(p[k]-p[k+3])/q[k] for k in range(3)]
        require(all(t>0 and t<arb(17)/25 for t in q),'peak exclusion')
        require(all(abs(Y[i,j]+Y[i+3,j+3])>0 for i in range(3) for j in range(i)),'off-diagonal marginal')
        if mode:
            for t,z in zip(D,[468,441,534]):
                require(t*1000>z and t*1000<z+1,'R score')
        def ent(v):return sum(contribution(t) for t in v)
        info-=ent(A)+ent(q)-ent(p)
        print(mode,'scores',D)
    print(prec,'gap',info)
    require(info>0,'gap')

if __name__=='__main__':
    M=example()
    rational(M)
    for prec in (160,256):intervals(M,prec)
