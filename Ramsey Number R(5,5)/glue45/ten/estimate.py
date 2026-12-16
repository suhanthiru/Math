"""Generate support-function witnesses for the mixed-degree case.
All claimed rejections must be checked exactly by the independent reader.
"""
from collections import defaultdict,Counter
from itertools import product
from functools import lru_cache
from math import gcd
import os,sys
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../.solver')
import highspy as hs
import numpy as np
# Expose all L values. In the least-frequent colour, codegree 12 can occur only with L=2.
rate=int(sys.argv[1]) if len(sys.argv)>1 else 999
cover=int(sys.argv[2]) if len(sys.argv)>2 else 45
L=[0,2,4]
caps=[21]*3
gram2=[999]*3;gram4=[999]*3;gram5=[rate]*3
GG=range(3)
@lru_cache(None)
def options(r,p):
    # Profiles for one sign, p vertices in that sign, low side of size 21
    q=r-p
    out=[]
    for i,g in enumerate(GG):
        lo=L[i]
        for h in range(0,15,2):
            s=lo+h
            if s>r:continue
            d=(p-q-s)//2
            high=r//2-6+(lo+3*s)//2
            for o in range(min(q,caps[i])+1):
                t=o+d
                if t<0 or t>=p or not r-24<=t+o<=21:continue
                if max(o,2*d+o-gram2[i],4*d-gram4[i],5*d-gram5[i])>high:continue
                out.append((i,s,lo,o))
    return out

@lru_cache(None)
def counts(reg):
    return [cover]*3,[cover]*3

def task(r,p,a,b,pc):
    q=r-p
    sizes=[p,q,45-r,3*r//2]
    # Rows 0,1,2 are equalities, all others are lower bounds.
    rhs=(3*r,p*q,48*r-(p-q)**2,a,-b,-pc,0,0,0,0,-3*r//2,0,0,0)
    reg=tuple(sorted({i for i,s,_,o in options(r,p) if s==0 and b}))
    B,J=counts(reg)
    groups=[set() for _ in range(4)]
    for side,k in enumerate([p,q]):
        n=r-k
        for i,s,l,o in options(r,k):
            if not s and (side==1 or not b):continue
            blue,red=0,0
            if side==1:
                blue=min(B[i],o)
                red=min(J[i],n-o)
                if blue+red<a:continue
            if not s:blue=o-q;red=-o
            u=min(s,2*(n-(a if side else 0)))
            groups[side].add((s,o,s*s+2*s,int(not s),-int(not s),0,
                u if not side else 0,u if side else 0,
                min(l,2*o),min(s-l,2*(n-o)),-s,s,blue,red))
    for s in range(0,min(16,r)+1,2):
        groups[2].add((s,0,s*s,0,0,-int(not s),0,0,0,0,0,0,0,0))
    groups[3]=[(0,0,8,0,0,0,-1,-1,-1,-1,1,-2,0,0),
               (0,0,-8,0,0,0,0,0,0,0,1,-2,0,0),(0,)*14]
    for group,n in zip(groups,sizes):
        if not group and n:return None
    return np.array(rhs,dtype=np.int64),np.array(sizes),[np.array(sorted(g),dtype=np.int64) if len(g) else np.zeros((1,14),dtype=np.int64) for g in groups]

def works(spec,alpha):
    target,sizes,groups=spec
    return alpha@target>sum(k*(g@alpha).max() for k,g in zip(sizes,groups))
def find(spec):
    target,sizes,groups=spec
    u=hs.Highs();u.setOptionValue('threads',1);u.setOptionValue('output_flag',False)
    n=18
    lo=np.array([-1.]*3+[0.]*11+[-hs.kHighsInf]*4)
    hi=np.array([1.]*14+[hs.kHighsInf]*4)
    u.addCols(n,np.r_[-target,sizes],lo,hi,0,[],[],[])
    for k,g in enumerate(groups):
        h=np.zeros((len(g),18))
        h[:,:14]=g;h[:,14+k]=-1
        i,j=np.nonzero(h)
        u.addRows(len(g),np.full(len(g),-hs.kHighsInf),np.zeros(len(g)),len(i),np.r_[0,np.cumsum(np.count_nonzero(h,axis=1))],j,h[i,j])
    u.run()
    if u.getModelStatus()!=hs.HighsModelStatus.kOptimal:raise RuntimeError(u.getModelStatus())
    if u.getObjectiveValue()>-1e-7:return None
    x=np.array(u.getSolution().col_value[:14])
    for scale in [1,2,3,4,5,6,10,12,20,24,30,50,100,250,500,1000,10000,1000000]:
        w=np.rint(x*scale).astype(np.int64)
        if works(spec,w):return w//gcd(*map(int,w))
    raise RuntimeError('rounding')

memo=[]
def generate(r,p,a,b,pc,propose=True):
    spec=task(r,p,a,b,pc)
    if not spec:return -1
    for i,w in enumerate(memo):
        if works(spec,w):return i
    if not propose:return -2
    w=find(spec)
    if w is None:return -2
    memo.append(w)
    return len(memo)-1
def cases(r,p):
    if 2*p>=r:yield 0,0,45
    for a,b,pc in [(1,1,21),(2,11,10),(12,22,1),(23,p,0)]:
        if a<=p:yield a,min(b,p),pc
if __name__=='__main__':
    bad=[];proof=[]
    for r in range(2,45,2):
        left=[]
        for p in range(1,r+1):
            for a,b,pc in cases(r,p):
                val=generate(r,p,a,b,pc)
                if val!=-2:proof.append((r,p,a,b,val));continue
                for z in range(a,b+1):
                    val=generate(r,p,z,z,pc)
                    if val==-2:left.append((p,z));bad.append((r,p,z))
                    proof.append((r,p,z,z,val))
        print('r',r,'rows',len(proof),'vectors',len(memo),'open',len(left),left[:18],flush=True)
    with open(f'trial_{rate}_{cover}.cert','w') as f:
        for w in memo:print('W',*w,file=f)
        for v in proof:print('P',*v,file=f)
    print('unsettled cases',bad,flush=True)
