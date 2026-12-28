"""Exact sparse family and direct complex controls for the P2 certificate."""
from check_single import sumsq,agreement,traceop,phi
from fractions import Fraction as F
from itertools import combinations
from math import prod,comb
import numpy as np
X=[['0000','1012','1120','1201'],['1000','2211']]
Y=[['0222','2012','2120','2201'],['1222','0101']]
def supports(R):
    words=set(sum(R,[]))
    for i in range(4):assert len({w[i] for w in words})==3
    for g in R:
        assert all(agreement(a,b)<3 for a,b in combinations(g,2))
        for m in range(1,8):
            def ok(a,b):
                x,y=[''.join(u if q>>i&1 else v for i,(u,v) in enumerate(zip(a,b))) for q in (m,15-m)]
                return {x,y}!={a,b} and (x not in words or y not in words)
            assert any(ok(a,b) for a,b in combinations(g,2))
def det(R,t):
    A=F(0)
    for i in range(4):
        z=[0]*3
        for u in R:
            for a,s in zip(u,[t,1,1,1]):z[int(a[i])]+=F(s,2*(t+len(u)-1))
        A+=prod(z)
    return A
def check():
    assert len(set(sum(X+Y,[])))==12
    supports(X);supports(Y)
    for L in (1,2,3,4,12,20,10**6):
        t=L**2
        C={(a,b):s*r for x,y in zip(X,Y) for a,s in zip(x,[L,1,1,1]) for b,r in zip(y,[L,1,1,1])}
        S=[sum(sumsq(C,J) for J in combinations(range(4),i)) for i in range(5)]
        q=sum(F(-1,2)**i*z for i,z in enumerate(S))
        P=[sum(F((-1)**(i-j)*comb(i,j),3**i)*S[i] for i in range(j,5)) for j in range(5)]
        p=2*t**2+8*t+10
        assert S==[p,4*t**2+8*t+10,9,9,0]
        assert P[2:]==[0,F(1,3),0] and q==4*t+F(49,8)
        D=max(det(X,t),det(Y,t))
        assert 0<p*D/32<q
        if L==1:assert D==F(27,256) and p*D/32-F(9,16)*P[3]<0
        print('L',L,'q/p',q/p,'P2,3,4',list(map(str,P[2:])),'pD/32',float(p*D/32),flush=True)
    print('all 28 plane minor tests passed',flush=True)
def randoms():
    rng=np.random.default_rng(4601)
    error=0.
    for _ in range(12):
        def vec():return rng.normal(size=(81,2))+1j*rng.normal(size=(81,2))
        A=np.linalg.qr(vec())[0]/np.sqrt(2)
        B=vec();B/=np.linalg.norm(B)
        C=A@B.conj().T
        S=np.array([sum(np.linalg.norm(traceop(C,J))**2 for J in combinations(range(4),i)) for i in range(5)])
        P2=0
        for J in combinations(range(4),2):
            x=C.reshape([3]*8)
            for i in range(4):x=phi(x,i) if i in J else x-phi(x,i)
            P2+=np.linalg.norm(x)**2
        D=0
        for i in range(4):
            H=traceop(A@A.conj().T,[j for j in range(4) if j!=i])
            D+=np.real(np.linalg.det(H))
        q=(-.5)**np.arange(5)@S
        a=np.array([864,-432,264,-156,86])@S/864-9*1.5*D/864
        r=q+.5*P2-D/64
        assert r>0
        error=max(error,abs(a-r),abs(P2-(S[2]-S[3])/9-2*S[4]/27))
    print('12 complex controls, worst identity error',error,flush=True)
    assert error<1.e-12
if __name__=='__main__':
    assert __debug__
    check();randoms()
