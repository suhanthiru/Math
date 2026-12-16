"""Independent extension of a 4-dimensional BV certificate, exact integers.

Run the supplied second_checker/bv3.py on the decompressed JSON first.
This file constructs the two polynomials without either published generator,
using binomial sums for Chebyshev and Legendre. Only python-flint is needed.
"""
import gzip, json, hashlib, itertools, math, time
from pathlib import Path
from fractions import Fraction as Q
from math import comb
from flint import fmpz_mat
ROOT=Path(__file__).resolve().parent
DATA=ROOT/'data'/'contact'
def check(b,msg='verification failed'):
    if not b:raise ArithmeticError(msg)
def matrices():
    f=DATA/'second_checker'/'A4_N14_s1_3_d12_plain.json.gz'
    check(hashlib.sha256(f.read_bytes()).hexdigest()=='1bfffb42f0ffb1db76187128d35bac00b3730a65378b4821e85468461ed7bc77','data hash')
    C=json.loads(gzip.decompress(f.read_bytes()))
    check((C['n'],C['d'],Q(C['s']))==(4,12,Q(1,3)),'parameters')
    M=lambda c:[[Q(x) for x in r] for r in c]
    B=M(C['B']);F=list(map(M,C['F']));a=list(map(Q,C['a']))
    h=json.loads((DATA/'A4_N14_s1_3_d12_cert.json').read_bytes())
    check(B==M(h['B']) and F==list(map(M,h['F'])) and a==list(map(Q,h['a'])),'matrix versions disagree')
    check(len(F)==13 and len(a)==12 and min(a)>=0 and len(B)==2)
    for L,d in zip([B]+F,[2]+list(range(13,0,-1))):
        check(len(L)==d and all(len(r)==d for r in L) and [list(r) for r in zip(*L)]==L)
        u=math.lcm(*(v.denominator for row in L for v in row))
        for i in range(1,d+1):
            check(fmpz_mat([[int(u*z) for z in row[:i]] for row in L[:i]]).det()>0,'leading minor')
    return a,B,F

def T(i):
    if i==0:return {0:1}
    return {i-2*j:(-1)**j*i*comb(i-j,j)*2**(i-2*j)//(2*(i-j)) for j in range(i//2+1)}

def leg(k):
    # ((1-x^2)(1-y^2))^(k/2) P_k((z-xy)/sqrt((1-x^2)(1-y^2)))
    out={}
    for j in range(k//2+1):
        p=k-2*j
        c=Q((-1)**j*comb(k,j)*comb(2*k-2*j,k),1<<k)
        for u,v,h in itertools.product(range(j+1),range(j+1),range(p+1)):
            m=(2*u+p-h,2*v+p-h,h)
            val=c*comb(j,u)*comb(j,v)*comb(p,h)*(-1)**(u+v+p-h)
            out[m]=out.get(m,0)+val
    return out

def recover():
    a,B,F=matrices()
    obj=1+sum(a)+B[0][0]+sum(map(sum,F[0]))
    check(obj==Q(276682714362908656723,18446744073709551616),'objective')
    G={}
    for k,M in enumerate(F):
        P={}
        for i,row in enumerate(M):
            for j,c in enumerate(row):
                for u,b in T(i).items():
                    for v,d in T(j).items():P[u,v]=P.get((u,v),0)+b*c*d
        for (i,j,l),c in leg(k).items():
            for (u,v),d in P.items():
                m=(i+u,j+v,l)
                G[m]=G.get(m,0)+c*d
    H={}
    for m,c in G.items():
        for v in itertools.permutations(m):H[v]=H.get(v,0)+c/6
    check(max(map(max,H))==12,'degree')
    p=[Q(0)]*25;p[0]=1+2*B[0][1]+B[1][1]
    # Normalized U_k is the dimension-4 zonal
    for k,c in enumerate(a,1):
        for l in range(k//2+1):
            p[k-2*l]+=c*comb(k-l,l)*(-1)**l*(1<<(k-2*l))/(k+1)
    for (i,j,l),c in H.items():p[i+j]+=3*c
    H[0,0,0]+=B[1][1]
    return obj,p,H
def bern(a,b,n):
    # Power -> Bernstein via the shifted Taylor coefficients.
    L=math.lcm(a.denominator,b.denominator)
    x=int(a*L);w=int((b-a)*L)
    D=math.lcm(*(comb(n,j) for j in range(n+1)))
    U=fmpz_mat([[comb(k,j)*x**(k-j)*w**j*L**(n-k) if k>=j else 0 for k in range(n+1)] for j in range(n+1)])
    V=fmpz_mat([[comb(i,j)*(D//comb(n,j)) for j in range(n+1)] for i in range(n+1)])
    return V*U
def half(n):
    # de Casteljau at 1/2
    L=[[comb(i,j)<<(n-i) for j in range(n+1)] for i in range(n+1)]
    return fmpz_mat(L),fmpz_mat([row[::-1] for row in L[::-1]])

def tensor(abc,H):
    D=math.lcm(*(v.denominator for v in H.values()))
    X,Y,Z=abc
    R=[Y*fmpz_mat([[int(D*H.get((i,j,k),0)) for k in range(13)] for j in range(13)])*Z.transpose() for i in range(13)]
    return [sum((R[j]*X[i,j] for j in range(13)),fmpz_mat(13,13)) for i in range(13)]
def closes(G,D):
    p,q=0,1
    v,w=1,0
    for g,d in zip(G,D):
        for a,b in zip(g.entries(),d.entries()):
            if a>0:
                if b>=0:return False
                if p*(-b)<q*a:p,q=a,-b
            elif b>0 and -w*a<v*b:
                v,w=-a,b
            if w*p>v*q:return False
    return True
def prove(s,eps):
    obj,p,H=recover()
    check(s>Q(1,3) and eps>=0 and 15-obj-182*eps>0,'strict inequality')
    print('Objective',obj,'margin',15-obj-182*eps)
    t=Q(1,3)
    L=math.lcm(*(z.denominator for z in p))
    check(max((bern(t,s,24)*fmpz_mat(25,1,[int(z*L) for z in p])).entries())<0,'pair')
    print('pair strict on extension')
    H[0,0,0]-=eps
    D={(0,0,0):1,(2,0,0):-1,(0,2,0):-1,(0,0,2):-1,(1,1,1):2}
    A=bern(t,s,12);B=bern(Q(-1),s,12)
    abc=(A,B,B)
    q=[(tensor(abc,H),tensor(abc,D),0)]
    splits=0;depth=0;U=half(12)
    while q:
        G,E,l=q.pop()
        depth=max(l,depth)
        if closes(G,E):continue
        check(l<32 and splits<5000,'subdivision budget')
        splits+=1
        for S in U:
            op=(lambda M:S*M) if l%2==0 else (lambda M:M*S.transpose())
            q.append(([op(m) for m in G],[op(m) for m in E],l+1))
    print('slab certified',splits,'splits','depth',depth)
    a=Q(31249,62500)
    check(Q(1,4)<a<Q(1,2) and (Q(1,2)-a*a)/(1-a*a)<=s,'projection')
    print('PASS subject to published BV base replay. At most 14 neighbours above',a)
if __name__=='__main__':
    t0=time.monotonic()
    prove(Q(1,3)+Q(1,70000),Q(549,10**8))
    print('seconds',time.monotonic()-t0)
