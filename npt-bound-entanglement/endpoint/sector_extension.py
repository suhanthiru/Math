"""Exact five-coefficient calculation downstream of two separate SDP proofs.
See sector-extension.md for their replay. Standard Python, no optimizer."""
from fractions import Fraction as Q
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE if (HERE/'combined.json').exists() else HERE.parent
S=Q(4979,10000)
R=Q(2489,5000)
G=Q(100000,7866333)
T=Q(497912279097,10**12)
def inputs():
    K=Q(131,1440)**4*Q(31,180)
    sums=[]
    for f,r,sha,sgn in [('four',S,'dce9c7ec07ccae192c37943785ef47f746e6dabfe176835b481d93673958b280',-1),
                        ('neighbor',R,'331c0d1a5e5bdb0ac0841ac37c3c85f420a74f3e20b15f95dd8e687ab9ab2c07',1)]:
        z=json.loads((ROOT/(f+'.json')).read_text())
        assert z['certificate_sha256']==sha and Q(z['t'])==r
        assert z['orbits']=={'31':6892,'13':6892,'22':14837,'40':683,'04':683}
        assert z['blocks']==4893 and Q(z['K'])==K and z['L']==162**4
        assert z['residual_L1'].keys()==z['orbits'].keys()
        norms=[Q(x) for x in z['residual_L1'].values()]
        assert min(norms)>=0
        err=K*162**4*sum(norms)
        assert err==Q(z['cost'])
        sums.append(2*(Q(z['nu'])+sgn*err))
    u=sums[0]-G*sums[1]
    z=json.loads((ROOT/'combined.json').read_text())
    assert G==Q(z['gamma']) and u==Q(z['signed_margin'])
    assert 0<u<1-G
    old=(S-G*R)/(1-G-u)
    assert old==Q(z['exact']['t']) and S<old<T
    return u,old

def powers(t):return [(1-3*t)**j for j in range(5)]
def rows():
    u,old=inputs()
    a=[(x-G*y-u)/(1-G-u) for x,y in zip(powers(S),powers(R))]
    b=[x+y for x,y in zip(powers(Q(1,2)),[1,Q(-1,2),1,1,1])]
    assert (a[0],a[1])==(1,1-3*old)
    assert b==[2,-1,Q(5,4),Q(7,8),Q(17,16)]
    return a,b,old
def dual(t,a,b):
    c=powers(t)
    u,v=a[1]-1,b[1]-2
    x,y=a[3]-1,b[3]-2
    f,h=c[1]-1,c[3]-1
    A=(f*y-v*h)/(u*y-v*x)
    B=(u*h-f*x)/(u*y-v*x)
    g=1-A-2*B
    d=[r-A*s-B*l-g for r,s,l in zip(c,a,b)]
    assert d[0]==d[1]==d[3]==0 and min(A,B,d[2],d[4])>0
    return A,B,g,d
def extremal(a,b):
    u,v=a[1]-1,b[1]-2
    x,y=a[3]-1,b[3]-2
    p1=(2*x-y)/(u*y-v*x)
    p3=(v-2*u)/(u*y-v*x)
    w=[1-p1-p3,p1,0,p3,0]
    assert min(w)>=0 and sum(w)==1
    for c in (a,b):assert sum(x*y for x,y in zip(w,c))==0
    return w
def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    a,b,old=rows()
    z=extremal(a,b)
    print('previous %.15f'%float(old),'gain %.12g'%float(T-old))
    print('two-row saturation profile',[float(x) for x in z])
    for t in (T,T+Q(1,10**12),Q(1,2)):
        A,B,g,d=dual(t,a,b)
        print('t',t,'A %.16g B %.16g g %.16g D coeff %.16g'%(float(A),float(B),float(g),float(B/16)))
        print('d2 %.16g d4 %.16g'%(float(d[2]),float(d[4])))
        assert g==sum(x*y for x,y in zip(z,powers(t)))
        if t==T:assert g>Q(14,10**14)
        elif t<Q(1,2):assert g<0
        else:
            assert g>Q(-4192511,10**9)
            assert d[2]>Q(9403,10**6) and d[4]>Q(7003,10**6) and B/16>Q(33,10**7)
            assert -g/2<Q(2096256,10**9)
    print('SECTOR EXTENSION PASS')
if __name__=='__main__':main()
