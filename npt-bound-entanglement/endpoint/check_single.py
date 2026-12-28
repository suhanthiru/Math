"""Elementary four-site controls. The first uses exact integer arithmetic.
The second compares direct partial trace, scalar/traceless projection and
the unnormalized alternator term on random complex rank-two inputs.
"""
from itertools import product,combinations,permutations
from math import comb,prod
from collections import defaultdict
from fractions import Fraction
import numpy as np
X=[['0000','2211','2120','0011'],['1000','0112','1101']]
Y=[['0222','1101','0112'],['1222','2011','2220']]
def agreement(u,v):return sum(a==b for a,b in zip(u,v))
def minors(L):
    words=set(L[0]+L[1])
    assert len(words)==len(L[0])+len(L[1])
    assert all(len({v[i] for v in words})==3 for i in range(4))
    for group in L:
        assert all(agreement(a,b)<3 for a,b in combinations(group,2))
        a,b=group[:2]
        assert agreement(a,b)==0
        for m in range(1,8):
            corners=[''.join(u if q>>i&1 else v for i,(u,v) in enumerate(zip(a,b))) for q in (m,15-m)]
            assert not all(v in words for v in corners)
def sumsq(C,sites):
    out=defaultdict(int)
    for (u,v),g in C.items():
        if all(u[i]==v[i] for i in sites):
            rem=tuple(i for i in range(4) if i not in sites)
            out[''.join(u[i] for i in rem),''.join(v[i] for i in rem)]+=g
    return sum(v*v for v in out.values())
def example():
    minors(X);minors(Y)
    for L,e in product([1,2,3,5,11,10**6],[0,1]):
        t=L*L
        C={(a,b):s*r for x,y in zip(X,Y) for a,s in zip(x,[L,1,1,e]) for b,r in zip(y,[L,1,1])}
        S=[sum(sumsq(C,J) for J in combinations(range(4),i)) for i in range(5)]
        p=(2*t+4+e*e)*(t+2)
        assert S==[p,4*t*t+8*t+6+(t+3)*e*e,e*e,0,0]
        q=sum(Fraction(-1,2)**i*z for i,z in enumerate(S))
        D=Fraction(0)
        for i in range(4):
            c=[0]*3
            for y in Y:
                for a,s in zip(y,[t,1,1]):c[int(a[i])]+=s
            D+=Fraction(prod(c),(2*t+4)**3)
        assert D==Fraction(t*t+8*t+4,4*(t+2)**3)
        assert Fraction(3,4)*p*D>S[2]
        assert q==4*t+5+Fraction(2*t+3,4)*e*e
        if L in [1,10**6]:print('L',L,'extra',e,'S2',S[2],'q/p',q/p,'co-range D',D)
    print('all 28 two-row minors and 12 exact parameter cases passed')
def traceop(C,J):
    D=C.reshape([3]*8)
    n=4
    for i in sorted(J,reverse=True):D=D.trace(axis1=i,axis2=i+n);n-=1
    return D
def phi(V,i):
    a=np.moveaxis(V,(i,i+4),(-2,-1))
    return np.moveaxis(a.trace(axis1=-2,axis2=-1)[...,None,None]*np.eye(3)/3,(-2,-1),(i,i+4))
def controls():
    rng=np.random.default_rng(39427)
    worst=0.;low=1.e9
    for k in range(10):
        def rand():return rng.normal(size=(81,2))+1j*rng.normal(size=(81,2))
        A=np.linalg.qr(rand())[0]/np.sqrt(2)
        B=rand();B/=np.linalg.norm(B)
        C=A@B.conj().T
        S=np.array([sum(np.linalg.norm(traceop(C,J))**2 for J in combinations(range(4),i)) for i in range(5)])
        prob=np.zeros(5)
        for bits in product(range(2),repeat=4):
            U=C.reshape([3]*8)
            for i,b in enumerate(bits):
                T=phi(U,i);U=T if b else U-T
            prob[sum(bits)]+=np.linalg.norm(U)**2
        V=np.array([sum(comb(i,j)*(-1)**(i-j)*S[i]/3**i for i in range(j,5)) for j in range(5)])
        D=alt=0.
        for i in range(4):
            F=np.moveaxis(A.reshape(3,3,3,3,2),i,0).reshape(3,54)
            R=F@F.conj().T
            D+=np.linalg.det(R).real
            Z=np.kron(np.kron(R,R),R).reshape([3]*6)
            for h in permutations(range(3)):
                s=(-1)**sum(a>b for a,b in combinations(h,2))
                alt+=s*np.trace(Z.transpose(h+(3,4,5)).reshape(27,27)).real/4
        L=np.dot([864,-432,252,-126,59],S)-9*alt
        q=(-.5)**np.arange(5)@S
        rhs=432*(q+S[0]-1.5*prob[1]-S[0]*D/16)
        worst=max(worst,abs(L-rhs)/432,abs(alt-1.5*D),np.max(abs(V-prob)))
        low=min(low,L)
    print('complex controls',10,'worst discrepancy',worst,'least normalized slack',low/432)
    assert low>0 and worst<1.e-11
if __name__=='__main__':
    assert __debug__
    example();controls()
