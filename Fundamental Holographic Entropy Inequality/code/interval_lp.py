"""Branch with exact rational witnesses on the projected T8 obstruction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from fractions import Fraction
from functools import reduce
import math,sys,time,json
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,'.')
from verify_t8 import L,R,WORDS,PARTIES
S=['ABDFH','ABEGH','ACDGH','ACEFH']
T=[(t,w) for t,w in R if 'A' in t]
X=[tuple(map(int,x)) for x in WORDS.split()]
n=len(T)*len(X)
def w(x):return ''.join(map(str,x))
def before(x,z):return x!=z and all(a<=b for a,b in zip(x,z))
def cov(x,p):
    if p=='H':return x[0]+sum(min(1,v) for v in x[1:])
    return sum(m for m,r in zip(x,S) if p in r)

def model():
    a=[]
    for i,x in enumerate(X):
        for j,(t,c) in enumerate(T):
            a.append((f'lo_{w(x)}_{t}',{i*len(T)+j:-1},0))
            a.append((f'hi_{w(x)}_{t}',{i*len(T)+j:1},c))
        a.append((f'upper_{w(x)}',{i*len(T)+j:1 for j in range(len(T))},sum(x)))
        for p in 'ABCDEFGH':
            if not cov(x,p):continue
            a.append((f'cover_{w(x)}_{p}',{i*len(T)+j:-1 for j,(t,c) in enumerate(T) if p in t},-cov(x,p)))
    for i,x in enumerate(X):
        for z in X:
            if not before(x,z) or any(before(x,t) and before(t,z) for t in X):continue
            for j,(t,c) in enumerate(T):
                a.append((f'le_{w(x)}_{w(z)}_{t}',{i*len(T)+j:1,X.index(z)*len(T)+j:-1},0))
    return a
def matrix(a):
    M=np.zeros((len(a),n+1),np.int64)
    for i,(name,c,b) in enumerate(a):
        M[i,-1]=b
        for j,k in c.items():M[i,j]=k
    return M
def dual(M):
    r=linprog(np.ones(len(M)),A_eq=M.T,b_eq=[0]*n+[-1],bounds=(0,None),method='highs-ds')
    if not r.success:raise RuntimeError(r.message)
    for scale in (80,10000,10000000):
        co=[Fraction(float(y)).limit_denominator(scale) for y in r.x]
        k=math.lcm(*(v.denominator for v in co))
        v=[int(y*k) for y in co]
        if min(v)<0:continue
        if all(not x for x in np.array(v,dtype=object)@M[:,:-1]) and sum(x*y for x,y in zip(v,M[:,-1].tolist()))<0:
            return {i:a for i,a in enumerate(v) if a}
    raise ArithmeticError
def solve(a,style=0,quiet=True,limit=150):
    count=0
    track=[]
    def rec(rows,depth):
        nonlocal count
        M=matrix(rows)
        res=linprog(np.zeros(n),A_ub=M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs-ds')
        count+=1
        if count>limit:raise TimeoutError
        if res.status==2:
            t=dual(M)
            if not quiet:print(' '*depth,'clash',len(t),max(t.values()),flush=True)
            track.append((len(t),sum(t.values()),max(t.values())))
            return {'mul':{rows[i][0]:m for i,m in t.items()}}
        assert res.success
        diff=np.abs(np.rint(res.x)-res.x)
        if max(diff)<1e-6:raise RuntimeError('integer solution')
        idx=np.flatnonzero(diff>1e-5)
        if style:
            scored=[]
            for j in idx:
                v=math.floor(res.x[j])
                low=high=0.
                for s in [-1,1]:
                    obj=np.zeros(n);obj[j]=s
                    f=linprog(obj,A_ub=M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs-ds')
                    if s<0:high=-f.fun
                    else:low=f.fun
                score=min(low-v,v+1-high)
                scored.append((score,low-high,int(j)))
                if score>1e-6:break
            j=max(scored)[2]
        else:j=int(np.argmax(diff))
        v=math.floor(res.x[j])
        if not quiet:print(' '*depth,'branch',j,res.x[j],len(idx),flush=True)
        return {'j':j,'v':v,
                'left':rec(rows+[(f'b{depth}',{j:1},v)],depth+1),
                'right':rec(rows+[(f'b{depth}',{j:-1},-v-1)],depth+1)}
    out=rec(a,0)
    print('nodes',count,'dual size',np.sum(track,0).tolist(),'peak',np.max(track,0).tolist(),flush=True)
    return out
if __name__=='__main__':
    a=model()
    print('interval',len(a),n,T,flush=True)
    z=solve(a,int(sys.argv[1]) if len(sys.argv)>1 else 0,False)
    Path('tmp/proof26lp.json').write_text(json.dumps(z,indent=2))
