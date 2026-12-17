"""Certified enlargement of the angle cutoff for an upper bound of 43.
Use only after the full upper certificate for the named kernel passes.
The proof bounds the exact coefficient norm of a radial derivative in
Chebyshev coordinates. The new edge polynomial contracts its argument.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
import zipfile,time,sys
import audit,tomar
from pathlib import Path
def say(*s):print(*s,flush=True)
def cheb(c,n):
    if n==0:return F(1)
    a,b=1,c
    for i in range(n-1):a,b=b,2*c*b-a
    return b
def shifts(c):
    # (8t)^i=(3v-2+3/v)^i; t=(3z-1)/4, z=(v+1/v)/2.
    V={0:1};out=[]
    for j in range(21):
        out.append([(u,w*(1+(u>0))) for u,w in V.items() if u>=0])
        B=defaultdict(int)
        for i,w in V.items():B[i-1]+=3*w;B[i]-=2*w;B[i+1]+=3*w
        V=B
    return out
def coefficients(P,n):
    # Return integer numerator Chebyshev expansion with denominator 8^20.
    if P.total_degree()>20:raise ValueError('polynomial degree')
    V=shifts(n)
    M={}
    for q,v in P.terms():
        if any(q[n:]):raise ValueError('variables')
        M[sum(int(r)<<(5*i) for i,r in enumerate(q))]=int(v)<<(3*(20-sum(map(int,q))))
    for k in range(n):
        A=defaultdict(int)
        step=1<<(5*k)
        for p,c in M.items():
            if not c:continue
            j=(p//step)&31
            base=p-j*step
            for h,w in V[j]:A[base+h*step]+=c*w
        M=A
    return M
def norms(P,n):
    M=coefficients(P,n)
    # z*d/dz T_j = j*(T_j+2 T_(j-2)+...+T_0 if even)
    U=defaultdict(int)
    for p,c in M.items():
        if not c:continue
        for k in range(n):
            q=1<<(5*k);j=(p//q)&31
            if not j:continue
            U[p]+=c*j
            for i in range(j-2,-1,-2):
                U[p+(i-j)*q]+=c*j*(1+(i>0))
    out=[]
    for r in range(41):
        out.append(sum(abs(u-r*M.get(p,0)) for p,u in U.items())+
                   r*sum(abs(q) for p,q in M.items() if p not in U))
    return out
def data(path):
    with zipfile.ZipFile(tomar.DEFAULT) as z:
        b,tags=tomar.info(z)
        if b!=256:raise ValueError('denominator')
        m=audit.Move(path,tags)
        K,P,D=tomar.make_kernel(z,b,tags,reader=m.setup)
        S=1-F(int(P[1].coeffs()[0]),D)
        alpha=(1+F(1,10**14))/S
        if not 0<alpha*K<m.upper<44 or alpha<=0:raise ValueError('upper')
        return alpha,K,P,D
def main(path,exponent=0):
    alpha,K,P,D=data(path)
    total=[F(0)]*41
    for k in (2,3,4):
        H=norms(P[k],comb(k,2))
        terms=[alpha*F(v*comb(44,k),D*(8**20)) for v in H]
        best=min(range(len(H)),key=H.__getitem__)
        say('union',k,'derivative norm',float(terms[0]/comb(44,k)),'weighted',float(terms[0]),
            'best exponent',best,'norm',float(terms[best]/comb(44,k)))
        total=[a+b for a,b in zip(total,terms)]
    s=min(range(len(total)),key=total.__getitem__)
    value=alpha*K
    for r in sorted({0,s}):
        B=total[r]
        say('combined',r,'weighted derivative norm',float(B),'estimate delta',float(3*(44-value)/(4*B)))
    if not exponent:return
    r=s
    delta=F(str(exponent))
    a=1+4*delta/3
    bound=total[r]*(a-1)*a**r*cheb(a,20)
    if not (delta>0 and value+bound<44):raise ArithmeticError('angle extension failed')
    say('PASS enlarged cutoff',F(1,2)+delta,'delta',delta,'power',r)
    say('bound',float(value+bound),'total norm',total[r],'exact margin',44-value-bound)
if __name__=='__main__':main(*sys.argv[1:])
