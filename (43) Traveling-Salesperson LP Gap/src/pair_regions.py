"""Necessary finite programs for the exchange-symmetric iid-pair ansatz.
Variables start with rho = probability active, C,D,M = weights given
agreement type (none, both, mixed) multiplied by rho. A cut of size h
requires rho-M >= 1/(2-h) in the symmetric singleton law.
"""
from itertools import product
from collections import Counter
import os
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def pairs(a,b,c):
    P=(1-a-b+c,b-c,a-c,c)
    T=Counter()
    f=(0,2,1)
    for u,v in product(range(4),repeat=2):
        if P[u]>1e-12 and P[v]>1e-12:T[f[(u>>1)+(v>>1)],f[(u%2)+(v%2)]]+=P[u]*P[v]
    return T

def solve(h,overlap=3,rho=None):
    p=[(1-h)**2,h*h,2*h*(1-h)]
    b=[];ii=[];jj=[];vv=[]
    ub=[]
    def cons(x,r=0):
        for j,v in x:
            if v:ii.append(len(b));jj.append(j);vv.append(v)
        b.append(r)
    for j in range(1,4):cons([(j,1),(0,-1)])
    cons([(0,1)],1)
    if rho:cons([(0,1)],rho)
    n=4
    from itertools import combinations_with_replacement
    for c in combinations_with_replacement((h*i/(overlap-1) for i in range(overlap)),3):
        T=[pairs(h,h,r) for r in c]
        ind={}
        for st in product(range(3),repeat=3):
            m=[T[i][st[i-1],st[i]] for i in range(3)]
            if min(m)<1e-9:continue
            ind[st]=n;n+=1
            for e in range(3):cons([(n-1,1),(1+st[e],-m[e]*m[(e+1)%3]/p[st[e]])])
        for i in range(3):
            for (u,v),z in T[i].items():
                if z>1e-9:
                    cons([(j,-1) for st,j in ind.items() if st[i-1]==u and st[i]==v]+
                         [(1+u,z),(1+v,z),(0,-z)])
        cons([(0,3)]+[(1+j,-3*p[j]) for j in range(3)]+[(j,1) for j in ind.values()],1)
    m=coo_matrix((vv,(ii,jj)),shape=(len(b),n)).tocsr()
    cost=np.zeros(n);cost[0]=-1;cost[3]=1
    ans=linprog(cost,A_ub=m,b_ub=b,bounds=(0,None),method='highs')
    print('%7.4f  target %.8f  limit %.8f  delta %.8f'%(h,1/(2-h),-ans.fun,-ans.fun-1/(2-h)),
            'data',np.round(ans.x[:4],7),flush=True)

if __name__=='__main__':
    for x in [1/6,.167,.17,.172,.175,.18,.19,.20,.22,.25,.3,1/3,.4,.5]:
        solve(x,4)
