"""Separate check on rational circle charts using explicit channel rows.

Uses only the analytic second derivative bound from the manuscript and
the integer matrices. Evaluates new entropies from the two invariants
of a real matrix on the active plane. Tests all four charts.
"""
from flint import arb, arb_mat, ctx
from itertools import permutations
ctx.prec=176
U=[[18,0,0],[0,50,-15],[0,-15,21]]
V=[[136,-1,-1],[-1,63,-16],[-1,-16,22]]
C=[[45,0,6],[0,37,-11],[-6,-23,15]]
assert C[0][1]+C[1][2]+C[2][0]==C[1][0]+C[2][1]+C[0][2]==-17
A=arb_mat(U)/310
B=arb_mat(V)/310
M=A+B

def z(x):
    assert x>0
    return x*x.log()

def trace(a):return sum(a[i,i] for i in range(a.nrows()))
def minor(m,k):
    r=0
    for p in permutations(range(k)):
        v=(-1)**sum(p[i]>p[j]for i in range(k) for j in range(i+1,k))
        for i,j in enumerate(p):v*=m[i][j]
        r+=v
    return r

def checks():
    ct=[list(r)for r in zip(*C)]
    H=[a+b for a,b in zip(U+ct,C+V)]
    D=[a+b for a,b in zip(U+C,ct+V)]
    assert [minor(H,i)for i in range(1,7)]==[18,900,14850,316575,8137980,21128373]
    assert minor(D,6)==-3971043
    for m in [A,B,M]:
        D=[[310*m[i,j]-arb(62)/5*(i==j)for j in range(3)]for i in range(3)]
        assert min(minor(D,j)for j in range(1,4))>0

def spectrum(m):
    # Cubic with three real roots. Independent of a matrix eigensolver.
    u=trace(m)/3
    x=m-arb_mat([[u*int(i==j)for j in range(3)]for i in range(3)])
    a=(trace(x*x)/6).sqrt()
    b=(x.det()/(2*a**3)).acos()/3
    vals=[u+2*a*(b+k*2*arb.pi()/3).cos()for k in range(3)]
    assert (sum(vals)-trace(m)).contains(0)
    return sum(map(z,vals))
def old(m):return spectrum(m)-sum(z(m[k,k])for k in range(3))
def cross():
    def i(x,z0):
        h=lambda v:z((1+v)/2)+z((1-v)/2)
        return h((x*x+z0*z0).sqrt())-h(x)-h(z0)
    s=[sum(map(sum,k))for k in (U,V,C)]
    tot=[sum(k[j][j]for j in range(3))for k in (U,V,C)]
    def val(d):
        a,b,c=map(arb,d)
        return (a+b)*i((a-b)/(a+b),2*c/(a+b))
    return (val(s)+val([3*x-y for x,y in zip(tot,s)]))/930-val(tot)/310

def new(c,s,weight=1):
    q=[arb(3).sqrt()/3]*3
    a=c*(arb(weight)/6).sqrt()
    b=s*(arb(weight)/2).sqrt()
    R=arb_mat([q,[2*a,b-a,-b-a]])
    K=R.transpose()
    W=arb_mat([[1,arb(2).sqrt()]])
    Y=W.transpose()
    def out(m):
        d=R*m*K
        t=trace(d)
        h=(2*trace(d*d)-t*t).sqrt()
        p=(W*d*Y)[0,0]/3
        n=trace(m)
        return z((t+h)/2)+z((t-h)/2)+z(n-t)-z(p)-z(n-p)
    return out(A)+out(B)-out(M)

def chart(j,threshold):
    def sample(t):
        a=1+t*t
        c=(1-t*t)/a;s=2*t/a
        for i in range(j):c,s=-s,c
        return new(c,s)-threshold
    stack=[(arb(0),arb(1),sample(arb(0)),sample(arb(1)),0)]
    n=0;dep=0
    while stack:
        x,y,p,q,k=stack.pop()
        # theta=2 atan(t)+j*pi/2, so a chart interval of width h has length <=2h.
        if min(p,q)>400*(y-x)**2:
            n+=1;dep=max(dep,k);continue
        assert min(p,q)>0 and k<24
        u=(x+y)/2
        v=sample(u)
        stack.extend([(x,u,p,v,k+1),(u,y,v,q,k+1)])
    return n,dep

def main():
    checks()
    l=old(A)+old(B)-old(M)
    d=new(arb(1),arb(0),arb(9)/10)
    e=cross()
    assert 1627<l*10**7<1628 and -1434<(l+e)*10**7<-1433
    assert 1354<(l-d)*10**7<1355
    for x,y in [(1,0),(-arb(1)/2,arb(3).sqrt()/2),(-arb(1)/2,-arb(3).sqrt()/2)]:
        assert new(x,y)*10**7>1822
    print('old',l,'new',d,'crossed bound',l+e)
    for j in range(4):
        print('chart',j,'arcs and depth',chart(j,l+arb(15)/10**6),flush=True)
if __name__=='__main__':main()
