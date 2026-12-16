"""Direct scalar Arb check of the two crossed estimates on the compressed plane."""
from flint import arb as R, ctx
from checks import h,check,bounds

def square(u,v,w):
    """Entries of the positive square root of [[u,v],[v,w]]."""
    det=u*w-v*v
    check(det>0 and u>0,'positive definite blocks')
    r=det.sqrt()
    s=(u+w+2*r).sqrt()
    return [[(u+r)/s,v/s],[v/s,(w+r)/s]]

def example(a,t,c):
    idx=[(i,j) for i in range(2) for j in range(2)]
    sign=(1,-1)
    d=(1-c*c).sqrt()
    p=[[(1+s*(a+q*c*t))/4 for q in sign] for s in sign]
    U=[square(p[0][j],(a+q*t)/4,p[1][j]) for j,q in enumerate(sign)]
    V=[square(p[i][0],s*d*t/4,p[i][1]) for i,s in enumerate(sign)]
    def y(i,j,k,l):return U[j][i][k]*V[k][j][l]/p[k][j].sqrt()
    f=lambda x,z:h(x)+h(z)-h((x*x+z*z).sqrt())
    B=sum(f(a+c*q*t,a+q*t) for q in sign)/2-f(a,a)
    sq=lambda u:u*u  # general arb powers at a sign-indefinite ball may be indeterminate
    norm=sum(sq(y(i,j,k,l)) for i,j in idx for k,l in idx)
    check(norm.is_finite() and norm.contains(1),'normalization')
    T=R(0);S=R(0);L=R(0)
    for i,j in idx:
        for k,l in idx:
            u=y(i,j,k,l);v=y(k,l,i,j)
            w=R(1)
            if i!=k and j!=l:
                x=(p[k][j]*p[i][l]/(p[i][j]*p[k][l])).log()/2
                w=x/x.sinh()
            T+=w*u*v
            S+=u*v
            L+=sq(u-v)/4
    check((1-(1+S)/2-L).contains(0),'symmetrization')
    check(T>0 and T<1-L and 1-L<1,'ordering')
    return B,B+L,B-(1-L).log(),B-T.log()

def test():
    for bits in (160,256):
        ctx.prec=bits
        print('bits',bits)
        for m in (5,10000):
            b,l,s,f=example(R(1)/5,R(1)/m,-R(1)/3)
            print('t=1/'+str(m),'raw, linear, simple and full',b,l,s,f)
            if m==5:
                bounds(b,-14287,-14286,10**9)
                bounds(s,897,898,10**7)
                bounds(l,897,898,10**7)
                bounds(f,193,195,10**6)
            else:
                bounds(b,-1031,-1030,10**14)
                bounds(s,143,144,10**13)
                bounds(l,143,144,10**13)
                bounds(f,389,390,10**13)
            check(l>0 and l<s and s<f,'strict correction')
    print('VERIFIED')
if __name__=='__main__':test()
