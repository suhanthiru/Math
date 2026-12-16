"""Discover two- and three-column rules for arbitrary rail matrices.

Two step matrices of total one share a middle marginal. Initial vertices
are a boundary state times a unit path in the two-step network. Intersect
with the five budget inequalities by integer double description. LP output
is used only to propose exact laws for the separate checker.
"""
import json
from fractions import Fraction
from functools import reduce
from itertools import product,combinations_with_replacement
from math import gcd,lcm
from pathlib import Path
from scipy.optimize import linprog
import numpy as np

STATES=list(product(range(2),repeat=3))

def cut(vertices,row,bit,dim=12):
    good=[];bad=[];result=[]
    for x,mask in vertices:
        value=sum(i*j for i,j in zip(x,row))
        if value>=0:result.append((x,mask|(bit if not value else 0)))
        if value>0:good.append((x,mask,value))
        if value<0:bad.append((x,mask,value))
    for x,m,a in good:
        for y,n,c in bad:
            common=m&n
            if common.bit_count()<dim-1:continue
            if any(u!=x and u!=y and common&p==common for u,p in vertices):continue
            ray=tuple(a*j-c*i for i,j in zip(x,y))
            d=reduce(gcd,ray)
            result.append((tuple(i//d for i in ray),common|bit))
    return result

def vertices():
    X=[]
    for i in range(8):
        for a,b,c in product(range(2),repeat=3):
            x=tuple(int(j in (i,8+a*2+b,12+b*2+c)) for j in range(16))
            X.append((x,sum((1-v)<<j for j,v in enumerate(x))))
    rows=[[1-3*t for t,i,j in STATES]+[0]*8]
    for left in [True,False]:
        for label in [0,1]:
            rows.append([-3*(s[1 if left else 2]^((1^s[0])&(1^label))) for s in STATES]
                +[4*int((j//2 if left else j%2)==label and int(left)==int(j<4)) for j in range(8)])
    for idx,row in enumerate(rows):
        X=cut(X,row,1<<(16+idx))
    return sorted(x for x,_ in X)

def solve(v):
    active=[(i,v[i]) for i in range(8) if v[i]]
    m=len(active);M=[];Z=[]
    def choices(p,t):return combinations_with_replacement([j for j in range(p,p+4) if v[j]],t+1)
    for idx,(k,wt) in enumerate(active):
        t,i,j=STATES[k]
        for u,w in product(choices(8,t),choices(12,t)):
            W=(*u,*w)
            links=[3*W.count(l) for l in range(8,16)]
            b=[0]*4
            for l in W:
                q=2*(l>=12)
                b[q]^=l//2%2;b[q+1]^=l%2
            hist=[i^b[0]^t,b[1]^b[2]^t,b[3]^j^t]
            M.append([int(z==idx) for z in range(m)]+links+[3*h for h in hist])
            Z.append((k,[l-8 for l in W],[1+h for h in hist]))
    A=np.array(M).T;W=sum(v[:8])
    r=linprog(np.zeros(len(Z)),A_eq=A[:m],b_eq=[z for _,z in active],
              A_ub=A[m:],b_ub=[4*z for z in v[8:]]+[W]*3)
    if not r.success:raise ValueError(('not lifted',v))
    w=[Fraction(float(x)).limit_denominator(10000) for x in r.x]
    d=lcm(*(p.denominator for p in w))
    return [[int(a*d),*z] for z,a in zip(Z,w) if a]

def vertices2(parity=False):
    X=[]
    for i,j in product(range(8),range(4)):
        x=tuple(int(k in (i,8+j)) for k in range(12))
        X.append((x,sum((1-v)<<j for j,v in enumerate(x))))
    rows=[[1-3*t for t,i,j in STATES]+[0]*4]
    for left in [1,0]:
        for g in [0,1]:
            rows.append([-3*(s[1 if left else 2]^((1^s[0])&(1^g))) for s in STATES]
                    +[4*int((j//2 if left else j%2)==g) for j in range(4)])
    if parity:
        for comp in range(2):
            rows.append([2-3*(i^j^(comp&(1^t))) for t,i,j in STATES]+[0]*4)
    for k,row in enumerate(rows):
        X=cut(X,row,1<<(12+k),10)
    return sorted(x for x,_ in X)

def local2(t,i,j):
    o=[i,i if t else 1-i,j if t else 1-j,j]
    cols=[]
    for f in product(range(3),repeat=6):
        e=[(0,1),(2,3),(0,3),(0,2),(1,3),(1,2)]
        d=o.copy();p=[1<<v for v in range(4)]
        for (u,v),w in zip(e,f):
            if w:
                d[u]+=w;d[v]+=w
                h=p[u]|p[v]
                for c in range(4):
                    if h>>c&1:p[c]=h
        if p[0]==15 and not any(z%2 for z in d):cols.append(f)
    return cols

def solve2(v,parity=False):
    W=sum(v[:8]);active=[i for i,c in enumerate(v[:8]) if c]
    terms=[(i,f) for i in active for f in cols2[i] if
           (not parity or min(f[:2])>=1) and all(x or not c for x,c in zip(v[8:],f[2:]))]
    M=[[int(k==i) for k in active]+list(f) for i,f in terms]
    m=len(active);A=np.array(M).T
    r=linprog(np.zeros(len(terms)),A_eq=A[:m],b_eq=[v[i] for i in active],
            A_ub=3*A[m:],b_ub=[4*W]*2+[4*z for z in v[8:]])
    if not r.success:raise ValueError(('not lifted',v))
    w=[Fraction(float(x)).limit_denominator(10000) for x in r.x]
    d=lcm(*(p.denominator for p in w))
    return [[int(a*d),i,[e for e,z in enumerate(f[2:]) for _ in range(z)],f[:2]]
            for (i,f),a in zip(terms,w) if a]

if __name__=='__main__':
    cols2=[local2(*s) for s in STATES]
    for filename,X,solver in [('strip',vertices(),solve),('strip2',vertices2(),solve2),
                              ('branch',vertices2(True),lambda v:solve2(v,True))]:
        print(filename,'vertices',len(X))
        with Path(f'cert/{filename}.jsonl').open('w',encoding='ascii') as f:
            for v in X:
                f.write(json.dumps([v,solver(v)],separators=(',',':'))+'\n')
