"""A fixed exterior law on a seven-vertex binary point.
Models with and without compulsory internal bundles are separate.
"""
from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import argparse

# vertices p, X0 X1 Y0 Y1 R0 R1.
outer=[(0,1,3),(0,2,1),(0,4,2),(0,5,5),(0,6,1)]
inside=[(3,6,4),(1,6,1),(2,5,1),(1,3,2),(2,4,4),(1,2,6),(3,4,6),(5,6,6)]
weights=[4,2,3]
O=[(0,0,1,1,0),(0,1,0,0,1),(2,0,0,2,0)]
def check():
    E=outer+inside
    for j in range(7):
        assert sum(w for u,v,w in E if j==u or j==v)==12
    mins=[]
    for i in range(1,64):
        S={j+1 for j in range(6) if (i>>j)&1}
        load=sum(w for u,v,w in E if (u in S)!=(v in S))
        assert load>=12
        if load==12:mins.append(S)
    for j,(_,_,w) in enumerate(outer):
        assert sum(a*R[j] for a,R in zip(weights,O))==2*w
    for i in range(32):
        assert sum(a*(sum(r for j,r in enumerate(R) if i>>j&1)%2) for a,R in zip(weights,O))<=6
    print('INPUT_OK',len(mins),'tight cuts',flush=True)

def candidates(unit=True,both=False,h=False,k=False):
    rows=[]
    for s,R in enumerate(O):
        for v in product(range(3),repeat=len(inside)):
            if unit and not min(v[5:]):continue
            if k and not sum(v[:3]):continue
            if h and not sum(v[3:5]):continue
            degrees=[0]*7;nb=[set() for _ in range(7)]
            for (i,j,w),m in zip(outer+inside,(*R,*v)):
                degrees[i]+=m;degrees[j]+=m
                if m:
                    nb[i].add(j);nb[j].add(i)
            if min(degrees)<2 or any(x%2 for x in degrees):continue
            seen={0};stack=[0]
            while stack:
                for j in nb[stack.pop()]-seen:seen.add(j);stack.append(j)
            if len(seen)<7:continue
            if both:
                seen={1};stack=[1]
                while stack:
                    for j in nb[stack.pop()]-seen-{0}:seen.add(j);stack.append(j)
                if len(seen)<6:continue
            rows.append((s,v))
    return rows

def run(unit=True,both=False,h=False,k=False,verbose=False,length=1):
    C=candidates(unit,both,h,k)
    # scale the conditional total by 9. Minimum factor on the internal
    # budgets. All outer rows remain at the stated probabilities.
    def counts(v):
        return [z if j<5 else (length*z if z else 2*(length-1)) for j,z in enumerate(v)]
    A=np.array([[int(s==j) for j in range(3)]+counts(v) for s,v in C]).T
    rhs=[2*w*(1 if j<5 else length) for j,(_,_,w) in enumerate(inside)]
    res=linprog([0]*len(C)+[1],A_eq=np.c_[A[:3],np.zeros(3)],b_eq=weights,
                A_ub=np.c_[A[3:],-np.array(rhs)],b_ub=[0]*8)
    assert res.success
    def r(t):return F(float(t)).limit_denominator(100000)
    cost=r(res.fun)
    print('CONDITIONAL',unit,both,h,k,'length',length,'terms',len(C),'factor',cost,flush=True)
    if verbose or cost>1:
        a=list(map(r,res.eqlin.marginals))
        b=list(map(lambda x:r(-x),res.ineqlin.marginals))
        assert all(a[s]<=sum(u*v for u,v in zip(b,counts(q))) for s,q in C)
        assert all(v>=0 for v in b)
        assert sum(w*v for w,v in zip(weights,a))==cost
        assert sum(w*v for w,v in zip(rhs,b))==1
        print('dual',list(map(str,a)),list(map(str,b)))
    if verbose:
        for (s,q),z in zip(C,res.x):
            if z>1e-8:print(s,q,r(z))
    return [[s,list(q),str(r(z))] for (s,q),z in zip(C,res.x) if z>1e-8],str(cost)

if __name__=='__main__':
    check()
    import json
    from pathlib import Path
    out={'outer':outer,'inside':inside,'mass':weights,'patterns':O}
    out['required']=run(verbose=True)
    for q in range(1,13):
        out[str(q)]=run(False,length=q)
    Path('cert/conditional.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
