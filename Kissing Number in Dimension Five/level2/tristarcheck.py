"""Independent verification of 3-root tests on an exact 1/128 grid.

External sublemmas: threshold 999/2000 gives at most 14 neighbours
and the S^2 bounds at cutoffs 1/5 and 251/1000 are 6 and 7.
See the auxiliary 15-, 7- and 8-site certificates. The bins select
which tests are required. Tests omitted from the list are not verified.
"""
from itertools import combinations
from math import ceil,comb
from fractions import Fraction as F
from hashlib import sha256
from collections import defaultdict,Counter
from pathlib import Path
from bisect import bisect_right
import json,sys
import numpy as np

D=128
A=F(999,2000)
S=F(1,2)
def check(b,why):
    if not b:raise ArithmeticError(why)
def bound(x):
    t=F(x,D)
    if t==-1 or 2*A*A>1+t:return 0,0,False
    L=2*A*A/(1+t);H=S/(1+t)
    if L>F(3,4):return 1,0,False
    z=(S-L)/(1-(L if L>S else H))
    k=2 if z< -S else 3 if z<F(-1,3) else 4 if z<0 else 6 if z<=F(1,5) else 7
    u=ceil(1000*z)
    check(-1<=z<=F(u,1000)<=F(251,1000),'projected bound')
    cover=(k in [2,3] and u*k< -1000 or k==4 and u<0 or
           k==6 and u<=200 or k==7 and u<=251)
    return k,u,cover
PAR={j:bound(j) for j in range(-D,D//2+1)}
def common(j,l,m):
    k=min(PAR[i][0] for i in (j,l,m))
    delta=D**3+2*j*l*m-D*(j*j+l*l+m*m)
    check(delta>=0,'triple determinant')
    if not delta:return k
    R=0
    for x,y,z in [(j,l,m),(l,m,j),(m,j,l)]:
        R+=2*min(0,y*z-D*x)
    Ltot=3*D*D-2*D*(j+l+m)-(j+l+m)**2+4*(j*l+l*m+j*m)
    P=Ltot-R
    check(P>=0,'positive entries')
    lo=F(D*(P*999**2+R*1000**2),delta*2000**2)
    hi=F(D*(R*999**2+P*1000**2),delta*2000**2)
    if lo>1:return 0
    if lo>F(3,4):return min(k,1)
    if lo>F(2,3):return min(k,2)
    if lo>S:return min(k,3)
    if hi>=1:return k
    cosine=(S-lo)/(1-hi)
    if cosine<F(3,10):return min(k,4)
    if cosine<S:return min(k,5)
    return k

def table(file,spec):
    doc=json.loads(Path(spec).read_bytes());cuts=doc['cuts']
    check(all(type(i) is int for i in cuts) and sorted(set(cuts))==cuts,'bins')
    f=1+len(cuts)
    labels=['star','pair','all']+[s+z for s in ('forward','back') for z in ('2','3','4','5','cover')]
    plan=defaultdict(list)
    for a,b in doc['terms']:
        check(a in labels and type(b) is int and 0<=b<f**3 and a not in plan[b],'family')
        plan[b].append(a)
    X=np.load(file,allow_pickle=False)
    W=X['w'];Y=X['x4']
    check(int(X['N'])==43 and len(Y)==len(W) and W.min()>0,'cardinality')
    Z=(Y*D).astype(np.int16)
    check((Z==Y*D).all() and Z.min()>=-D and 2*Z.max()<=D,'grid')
    den=max(x.as_integer_ratio()[1] for x in W.tolist())
    wt=[int(den*w) for w in W.tolist()]
    binid={j:bisect_right(cuts,j) for j in PAR}
    vals=Counter()
    edges=list(combinations(range(4),2))
    for g,q in zip(Z.tolist(),wt):
        H=[[D]*4 for j in range(4)]
        for (i,j),s in zip(edges,g):H[i][j]=H[j][i]=s
        for w in range(4):
            T=[i for i in range(4) if i!=w]
            ijk=sorted(binid[H[i][j]] for i,j in combinations(T,2))
            addr=(ijk[0]*f+ijk[1])*f+ijk[2]
            if 'all' in plan.get(addr,()):
                high=common(*(H[i][j] for i,j in combinations(T,2)))
                vals['all',addr]+=3*q*(high-40*all(H[w][i]==64 for i in T))
            for z in T:
                x,y=(i for i in T if i!=z)
                t=H[x][y];u=H[x][z];v=H[y][z]
                b,c=sorted((binid[u],binid[v]))
                a=(binid[t]*f+b)*f+c
                if a not in plan:continue
                i,j,r=H[w][x],H[w][y],H[w][z]
                K,s,cv=PAR[t]
                chosen=i==j==64;inc=u==v==64
                A1=D*(D**2-t*t-u*u-v*v)+2*t*u*v
                A2=D*(D**2-t*t-i*i-j*j)+2*t*i*j
                B0=r*(D**2-t*t)-D*(i*u+j*v)+t*(i*v+j*u)
                check(B0*B0<=A1*A2 and A1>=0 and A2>=0,'projection')
                C=A1*A2
                for label in plan[a]:
                    if label=='all':continue
                    if label=='star':val=14-(u==64)-(v==64)-40*(r==64)
                    elif label=='pair':val=K-inc-40*chosen
                    elif K<2 or A1==0:continue
                    else:
                        front=label.startswith('forward')
                        B=B0 if front else -B0
                        if label.endswith('cover'):
                            if not cv:continue
                            # B/sqrt(C)>= -s/1000, on positive residual length.
                            if s<0:yes=B>=0 and (1000*B)**2>=s*s*C
                            else:yes=B>=0 or (1000*B)**2<=s*s*C
                            val=K-1-(inc and front)-40*(chosen and A2>0 and yes)
                        else:
                            n=int(label[-1])
                            if n>K or front and inc:continue
                            b,d=([(0,1),(0,1),(1000+s,2000),(1000+2*s,3000),
                                  (max(s,0),1000),(max(s,0)**2,10**6)])[n]
                            yes=B>0 and d*B*B>b*C
                            val=n-1-40*(chosen and yes)
                    vals[label,a]+=q*val
    entries={(l,a):F(vals[l,a],12*sum(wt)) for l,a in doc['terms']}
    print('hashes',sha256(Path(file).read_bytes()).hexdigest(),sha256(Path(spec).read_bytes()).hexdigest())
    neg=Counter(l for (l,a),x in entries.items() if x<0)
    print('tests',len(entries),'negative',sum(neg.values()),'zero',list(entries.values()).count(0),dict(neg))
    print('worst',min(entries.items(),key=lambda x:x[1]))
    return entries
if __name__=='__main__':
    data=table(sys.argv[1],sys.argv[2])
    if len(sys.argv)>3:
        if sys.argv[3]=='prove':check(min(data.values())>=0,'negative triple test')
        elif sys.argv[3]=='reject':check(min(data.values())<0,'no strict separation')
        else:raise ValueError(sys.argv[3])
        print('PASS',sys.argv[3])
