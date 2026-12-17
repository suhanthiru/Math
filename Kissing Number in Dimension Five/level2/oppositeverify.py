"""Integer histogram and exact local shared-neighbour tests for gridded quadruples.
This implementation is independent of oppositecheck.py and opposite.py.
All angles are numerator integers over 128.  Inputs are dyadic numbers.
Requires the geometric bounds from aux7.json and aux8.json.
"""
import sys,hashlib
from math import comb
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import numpy as np
a=F(999,2000)
s0=F(251,1000)
def need(z,k):
    if not z:raise ArithmeticError(k)
def histogram(path):
    b=np.load(path,allow_pickle=False)
    X=b['x4'];W=b['w'];N=b['N'].item()
    need(N==43 and type(N) is int and X.shape==(len(W),6) and W.dtype==X.dtype==np.float64,'input')
    need((X>=-1).all() and (X<=.5).all() and (W>0).all(),'masses or bounds')
    Z=(X*128).astype(np.int16)
    need((Z==128*X).all() and 63<128*a<=64,'grid')
    pairs=[(0,5,1,3,2,4),(1,4,0,3,2,5),(2,3,0,4,1,5)]
    # In each perfect matching, both edges see the same four cross terms.
    # Shared neighbours correspond to full rows or columns of the 2x2 mask.
    C=Counter();Q=Counter();P=Counter()
    den=max(b.as_integer_ratio()[1] for b in W.tolist())
    m=N-2
    for x,w in zip(Z.tolist(),W.tolist()):
        v=int(w*den)
        for i,j,b,c,d,e in pairs:
            t,r=x[i],x[j]
            C[t]+=2*v;C[r]+=2*v
            Q[t]+=m*v*((x[b]==x[c]==64)+(x[d]==x[e]==64))
            Q[r]+=m*v*((x[b]==x[d]==64)+(x[c]==x[e]==64))
            if x[b]==x[c]==x[d]==x[e]==64:
                P[t,r]+=m*(m-1)*v;P[r,t]+=m*(m-1)*v
    need(sum(C.values())==12*sum(int(x*den) for x in W.tolist()),'total')
    print('file',hashlib.sha256(Path(path).read_bytes()).hexdigest())
    return C,Q,P,F(comb(N,2),sum(C.values()))
def by_angle(C,Q,P,w):
    out={}
    bad=Counter();zeros=0
    for j in range(-128,65):
        t=F(j,128);c=C[j];q=Q[j]
        z={k:P[j,k] for k in range(-128,65) if P[j,k]}
        p=sum(z.values())
        def test(name,u):
            nonlocal zeros
            out[j,name]=w*u
            if u<0:bad[name]+=1
            elif u==0:zeros+=1
        if 1+t<2*a*a:
            test('empty',-q-p)
            continue
        L=2*a*a/(1+t)
        if L>F(3,4):
            test('max',c-q);test('nopal',-p)
            continue
        s=(F(1,2)-L)/(1-(L if L>F(1,2) else F(1,2)/(1+t)))
        K=2 if s<F(-1,2) else 3 if s<F(-1,3) else 4 if s<0 else 6 if s<=F(1,5) else 7
        need(-1<=s<=s0,'cutoff')
        test('rank',F(K-1,2)*q-p)
        for i in range(1,K):test('int'+str(i),p-i*q+comb(i+1,2)*c)
        if L>F(1,2):
            if K>=3:
                u=L+(1-L)*(2*s*s-1)
                bad3=sum(h for k,h in z.items() if k<128*u)
                test('three',(K-1)*q-2*p-2*(K-2)*bad3)
            if K>=4:
                lo=L+(1-L)*(4*s*s/(1+s)-1)
                hi=F(2,3)/(1+t)-F(1,3)
                bad4=sum(h for k,h in z.items() if k<128*lo)
                test('four',3*q-2*p-bad4)
                if hi<F(1,2):
                    gap=sum(h for k,h in z.items() if 128*lo<=k<=128*hi)
                    test('opposite',q-p+2*gap)
        degree=lambda d:sum(h for k,h in z.items() if k<128*L and d*(L-F(k,128))**2>(1+(d-1)*s)*(1-L)**2)
        if K>=3:test('match',F(q,2)-degree(2))
        if K>=4:
            B=sum(h for k,h in z.items() if F(k,128)<=L-F(753,1000)*(1-L))
            test('forest',F(q*(K-1),K)-B)
            test('twice',q-degree(3))
    print('cuts',len(out),'negative',sum(bad.values()),'exact zeros',zeros,'families',sorted(bad.items()),'worst',min(out.items(),key=lambda kv:kv[1]))
    return out
def hall(C,Q,P,w):
    I=range(-25,-21);J=range(45,64)
    need(set(I)=={k for k in range(-128,65) if -199*128<=1000*k and 64*k<=-11*128},'window')
    need(set(J)=={k for k in range(-128,65) if 347*128<=1000*k<=499*128},'gap')
    c,d,q,z=(sum(A[k] for k in G) for A,G in [(C,I),(C,J),(Q,I),(Q,J)])
    p=sum(P[t,r] for t in I for r in C);g=sum(P[t,r] for t in I for r in J)
    def window(t,r):
        L=2*a*a/(1+t)
        h=(F(1,2)-L)/(1-L)
        return L+(1-L)*(4*h*h/(1+h)-1)<=r<=F(2,3)/(1+t)-F(1,3)
    b=sum(P[t,r] for t in I for r in J if window(F(t,128),F(r,128)))
    values=tuple(w*j for j in (c,d,q,z,p,q-3*c,F(p-q,2),b,g,F(6*z,7),6*d))
    print('hall terms',*(str(x) for x in values))
    return values
if __name__=='__main__':
    for s in [f for f in sys.argv[1:] if f!="--strict"]:
        a1=histogram(s)
        U=by_angle(*a1)
        if '--strict' in sys.argv and min(U.values())<0:raise ArithmeticError('negative test')
        H=hall(*a1)
        if Path(s).stem in ['gl1420','fg1420']:
            need(H[5]>H[9] and H[6]>H[8] and H[2]>4*H[0],'strict separation')
            if Path(s).stem=='gl1420':need(H[5]>H[10],'strict 2/3 bound')
