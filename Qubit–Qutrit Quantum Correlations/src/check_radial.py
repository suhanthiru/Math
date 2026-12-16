"""A full-rank, doubly biased negative derivative along a product line.
First path uses an analytic four-level spectrum and Arb intervals.
Second path evaluates the 6 by 6 state and both full tables using Acb.
"""
from flint import arb, acb, acb_mat,ctx
from interval_gram import require, entropy
from check_plane_examples import eye,adj,project,tensor,trace,char_entropy
from check_single import spectrum

def check(bits):
    ctx.prec=bits
    a=arb(1)/64
    l=arb(999)/1000
    t=arb(19)/20
    b=a*arb(2).sqrt()
    c=(arb(1)/2+arb(2).sqrt()/3).sqrt()
    s=1/(6*c)
    r=(b*b+4*t*t).sqrt()
    vals=[(1-t+b)/4,(1-t-b)/4,(1+t+r)/4,(1+t-r)/4]
    ds=[-arb(1)/4,-arb(1)/4,(1+4*t/r)/4,(1-4*t/r)/4]
    require(min(vals)>0,'faithful on plane')
    p=l/2
    x=a+c*t;y=a-p*c*t/(1-p)
    q=l*(char_entropy(b)+arb(2).log()+sum(v*v.log() for v in vals))
    m=2*(char_entropy(a)-p*char_entropy(x)-(1-p)*char_entropy(y))
    d=q-m
    der=l*(sum(v.log()*u for v,u in zip(vals,ds))-c*(x.atanh()-y.atanh()))
    print(bits,'G, derivative, radial derivative',d.str(19),der.str(19),(t*der).str(19))
    require(d>0 and der<-arb(7)/100,'derivative signs')
    I=eye(2);X=acb_mat([[0,1],[1,0]]);Y=acb_mat([[0,-1j],[1j,0]]);Z=acb_mat([[1,0],[0,-1]])
    U=acb_mat([[1,0],[0,1/arb(2).sqrt()],[0,1/arb(2).sqrt()]])
    w=acb_mat([[0],[1],[-1]])/arb(2).sqrt()
    alpha=(I+a*(Z+X))/2
    beta=l*U*adj(U)/2+(1-l)*project(w)
    J=tensor(I,U)
    K=(tensor(Z,c*Z+s*X)+tensor(X,c*X-s*Z)-tensor(Y,Y))/4
    B=l*J*K*adj(J)
    rho=tensor(alpha,beta)+t*B
    vals2=spectrum(rho)
    dg=sum(trace(B*P)*v.log() for v,P in vals2)
    gg=char_entropy(b)+char_entropy(2*l-1)+l*arb(2).log()-entropy(rho)
    def fourier(n):
        W=acb(-1,arb(3).sqrt())/2 if n==3 else acb(-1)
        return acb_mat([[W**((i*k)%n) for k in range(n)] for i in range(n)])/arb(n).sqrt()
    for A in [eye(6),tensor(fourier(2),fourier(3))]:
        R=adj(A)*rho*A
        DB=adj(A)*B*A
        for i in range(6):
            pp=R[i,i].real
            pa=sum(R[k,k].real for k in range(6) if k//3==i//3)
            pb=sum(R[k,k].real for k in range(6) if k%3==i%3)
            j=(pp/(pa*pb)).log()
            gg-=pp*j
            dg-=DB[i,i].real*j
    require(gg.overlaps(d) and dg.overlaps(der) and dg<-arb(7)/100 and gg>0,'matrix check')
    print('full 6 by 6 Acb check',gg.str(19),dg.str(19))

if __name__=='__main__':
    check(192);check(320)
