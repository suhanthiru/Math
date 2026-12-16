"""Verify the simple rank-two obstruction to two coefficient-one estimates."""
from flint import arb,arb_mat,ctx
def diag(x):
    return arb_mat([[x[0],0],[0,x[1]]])
def tr(a):return a[0,0]+a[1,1]
def square(a):return tr(a.transpose()*a)
def root(a):
    d=a.det().sqrt()
    return (a+diag([d,d]))/(tr(a)+2*d).sqrt()
def lg(a):
    h=tr(a)/2;s=(h*h-a.det()).sqrt()
    lo=h-s;hi=h+s
    if not lo>0:raise ArithmeticError('positivity')
    return ((a-diag([lo,lo]))*hi.log()+(diag([hi,hi])-a)*lo.log())/(2*s)
def dd(a,b):
    return tr(a*(lg(a)-lg(b)))-sum(a[i,i]*(a[i,i]/b[i,i]).log() for i in range(2))
def check(bits):
    ctx.prec=bits
    a=arb_mat([[4,1],[1,4]])/8
    b=arb_mat([[3,-100],[-100,30000]])/30003
    z=diag([(a[i,i]/b[i,i]).sqrt() for i in range(2)])
    r=dd(a,b)/square(root(a)-z*root(b))
    t=arb(1)/10**6
    p=t*a;q=(1-t)*b
    d=diag([(p[i,i]/(p[i,i]+q[i,i])).sqrt() for i in range(2)])
    e=diag([(q[i,i]/(p[i,i]+q[i,i])).sqrt() for i in range(2)])
    m=(dd(p,p+q)+dd(q,p+q))/square(e*root(p)-d*root(q))
    print(bits,'relative entropy ratio',r,'binary ratio',m)
    if not (0<r<arb(87)/100 and 0<m<arb(87)/100):raise ArithmeticError('ratio')
if __name__=='__main__':
    check(160);check(256)
