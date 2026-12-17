"""Exact rational input and entropic comparisons for the attenuated channel.

The first real-circle test uses angles and scalar entropy formulas. A
second test uses rational circle charts and interval matrices.
"""
from interval_gram import require,acb_mat,arb,ctx,entropy

P=[[18,0,0],[0,50,-15],[0,-15,21]]
T=[[136,-1,-1],[-1,63,-16],[-1,-16,22]]
C=[[45,0,6],[0,37,-11],[-6,-23,15]]
assert C[0][1]+C[1][2]+C[2][0]==C[1][0]+C[2][1]+C[0][2]==-17
B=[[x+y for x,y in zip(r,s)]for r,s in zip(P,T)]
R=310

def det(m):
    n=len(m)
    if n==1:return m[0][0]
    return sum((-1)**j*m[0][j]*det([a[:j]+a[j+1:]for a in m[1:]]) for j in range(n))

def minors(m):
    return [det([a[:j]for a in m[:j]])for j in range(1,len(m)+1)]

def matrix(pt=False):
    ct=[list(z)for z in zip(*C)]
    d,e=(ct,C) if pt else (C,ct)
    return [a+b for a,b in zip(P+e,d+T)]

def exact():
    assert sum(B[i][i]for i in range(3))==R
    assert minors(matrix())==[18,900,14850,316575,8137980,21128373]
    assert det(matrix(True))==-3971043
    for m in (P,T,B):
        vals=minors([[25*x-int(i==j)*R for j,x in enumerate(r)] for i,r in enumerate(m)])
        require(min(vals)>0,'spectral lower bound 1/25')
        print('shifted minors',vals)

def h(x):
    require(x>0,'positive input')
    return -x*x.log()

def Q(v):return sum(map(h,v))
def tot(m):return sum(m[i][i]for i in range(3))
def loss():
    def f(m):
        t=tot(m)
        return Q([arb(m[i][i])/R for i in range(3)])-entropy(acb_mat(m)/t)*t/R-h(arb(t)/R)
    return f(P)+f(T)-f(B)

def table():
    # Alice's X and Z expectations on q and on its complement.
    p=arb(244)/930
    x,z=-arb(132)/310,arb(194)/310
    a,b=-arb(126)/244,arb(126)/244
    assert sum(map(sum,P))==59 and sum(map(sum,T))==185 and sum(map(sum,C))==63
    def qubit(t):return Q([(1+t)/2,(1-t)/2])
    def k(a,b):return qubit(a)+qubit(b)-qubit((a*a+b*b).sqrt())-arb(2).log()
    return p*k(a,b)+(1-p)*k((x-p*a)/(1-p),(z-p*b)/(1-p))-k(x,z)

def prepare():
    sq2=arb(2).sqrt();sq3=arb(3).sqrt()
    q=[1/sq3]*3
    e=[i/(sq2*sq3)for i in [2,-1,-1]]
    w=[i/sq2 for i in [0,1,-1]]
    def data(m):
        def bil(a,b):return sum(a[i]*b[j]*m[i][j] for i in range(3) for j in range(3))/R
        return (arb(tot(m))/R,bil(q,q),bil(q,e),bil(q,w),bil(e,e),bil(e,w),bil(w,w))
    trip=list(map(data,(P,T,B)))
    def output(t,weight=1):
        c=t.cos()
        s=t.sin()
        def f(n,a,b,d,l,h0,k):
            v=weight*(l*c*c+2*h0*c*s+k*s*s)
            off=arb(weight).sqrt()*(b*c+d*s)
            r=(a+2*v+2*sq2*off)/3
            g=(a+v)/2
            y=(((a-v)/2)**2+off*off).sqrt()
            return Q([r,n-r])-Q([g+y,g-y,n-a-v])
        a,b,c0=[f(*r) for r in trip]
        return a+b-c0
    return output

def angular(out,L):
    # |d^2 L'/dtheta^2|<=800, so the secant overestimates by <=100 width^2.
    def verify(a,b,x,y,n):
        if min(x,y)>100*(a-b)**2:return (1,n)
        require(n<20 and min(x,y)>0,'angle comparison')
        m=(a+b)/2
        z=out(m)-L
        u,d=verify(a,m,x,z,n+1)
        v,e=verify(m,b,z,y,n+1)
        return u+v,max(d,e)
    a=arb(0);b=2*arb.pi()
    print('angular arcs and depth',verify(a,b,out(a)-L,out(b)-L,0))

def run():
    exact()
    for k in (160,256):
        ctx.prec=k
        L=loss()
        e=table()
        out=prepare()
        vs=[out(2*i*arb.pi()/3) for i in range(3)]
        new=out(arb(0),arb(9)/10)
        print('bits',k,'L',L,'cross',L+e)
        print('fixed',vs,'attenuated',new,'margin',L-new)
        require(1627<10**7*L<1628 and -1434<10**7*(e+L)<-1433,'original')
        require(1822<10**7*vs[0]<1823 and min(vs[1:])>arb(19)/10000,'pinches')
        require(273<10**7*new<274 and 1354<10**7*(L-new)<1355,'attenuation')
        if k==160:angular(out,L+arb(15)/10**6)
if __name__=='__main__':run()
