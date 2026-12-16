"""Find a seed with the invariant at both endpoint multipliers.
The linear program is used for discovery only.
Indices of the graph and point streams are zero based.
"""
import os
os.environ["OMP_NUM_THREADS"]=os.environ["OPENBLAS_NUM_THREADS"]="1"
from fractions import Fraction as Q
import argparse, json, sys
from pathlib import Path
from math import lcm

def instances(n,k,d):
    tag=f'{k}_{n}'
    with open(f'data/supports/{tag}.g6','rb') as G,open(f'data/cores/{tag}.txt','rb') as P:
        num=-1
        for i,line in enumerate(P):
            j,z,tail=line.split(b' ',2)
            if int(z)!=d:continue
            while num<int(j):s=next(G).strip();num+=1
            bits=''.join(bin(x-63)[2:].zfill(6) for x in s[1:])
            it=iter(map(int,tail.split()))
            edges=[(a,b,next(it)) for b in range(1,n) for a in range(b) if bits[b*(b-1)//2+a]=='1']
            if len(edges)!=n+k:raise ValueError((n,k,num))
            yield i,num,edges

def joined(n,edges,mask):
    S=list(range(n))
    for e,(a,b,c) in enumerate(edges):
        if mask>>e&1:
            u,v=S[a],S[b]
            if u!=v:S=[u if x==v else x for x in S]
    return len(set(S))==1

def generate(n,d,edges):
    U=sum(1<<i for i,(a,b,w) in enumerate(edges) if w==d)
    if not joined(n,edges,~U):return
    tree={0:0};mask=0
    while len(tree)<n:
        for i,(a,b,u) in enumerate(edges):
            if b in tree:a,b=b,a
            if a in tree and b not in tree:
                tree[b]=tree[a]^(1<<i);mask|=1<<i
                break
        else:raise ValueError('disconnected')
    F=[0]
    for i,(a,b,z) in enumerate(edges):
        if mask>>i&1:continue
        h=tree[a]^tree[b]^(1<<i)
        F+=[s^h for s in F]
    for s in F:
        if joined(n,edges,s|U):
            yield [1 if s>>i&1 else 2 if U>>i&1 else 0 for i in range(len(edges))]

def solve(d,edges,rows,endpoints,eps):
    import numpy as np
    from scipy.optimize import linprog
    unit,big,small=endpoints
    W=[r for r in rows if not (r[big] and r[small])]
    if not W:return
    A=np.array(W).T
    b=[4*c/d for a,v,c in edges]
    res=linprog([0]*len(W),A_ub=A,b_ub=b,
        A_eq=np.vstack((np.ones(len(W)),A[unit],A[small])),
        b_eq=[float(3+eps),4,4/d],method='highs-ds')
    if not res.success:return
    keep=[(r,Q(v).limit_denominator(10**6)) for r,v in zip(W,res.x) if v>1e-8]
    if sum(v for r,v in keep)!=3+eps:return
    M=lcm(*(v.denominator for r,v in keep))
    return dict(eps=str(eps),scale=M,rows=[[int(M*v),''.join(map(str,r))] for r,v in keep])

def run(n,k,d,eps):
    for idx,gid,E in instances(n,k,d):
        possible=[]
        for u in range(n):
            inc=sorted([(w,j) for j,(a,b,w) in enumerate(E) if u in (a,b)],reverse=True)
            if [t[0] for t in inc]==[d,d-1,1]:possible.append((u,[j for w,j in inc]))
        if not possible:continue
        R=list(generate(n,d,E))
        if not R:continue
        for u,H in possible:
            sol=[solve(d,E,R,H,e) for e in (Q(0),eps)]
            if all(sol):
                path=Path(f'cert/seed{k}.json')
                value=dict(n=n,k=k,d=d,vertex=u,star=H,index=idx,graph=gid,edges=E,endpoints=sol)
                path.write_text(json.dumps(value,indent=1)+'\n')
                print('SEED',n,k,d,u,idx,gid,H,[len(s['rows']) for s in sol],flush=True)
                return True

if __name__=='__main__':
    for k,d,e in [(5,3,'1/9'),(9,12,'1/24'),(8,8,'1/16'),(7,6,'1/12')]:
        for n in range(k+3,2*k+1):
            if run(n,k,d,Q(e)):break
            print('tried',n,k,d,flush=True)
