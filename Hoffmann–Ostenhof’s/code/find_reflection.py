"""Discover separators for an exceptional triple. Exact replay in reflection.py."""
from find_weights import words,mask,perms
from fractions import Fraction
from math import lcm
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import sys

def model(w,U):
    n=len(w)
    a,b,c=U
    if 2*c>n:return False
    if 2*c==n:return all(w[i]==w[-i] for i in range(1,n))
    spine=[]
    for k,t in [(0,b),(a,c),(a+b,a)]:
        d=n//2-t
        if n%2==0:spine.append(w[(k+d)%n])
        if any(w[(k+j)%n]!=w[(k-j)%n] for j in range(1,d+n%2)):return False
    return len(set(spine))<=1

def null_rows(M):
    """Solve the equality block over rationals with leftmost pivots."""
    B={}
    for row in M:
        d={int(j):Fraction(int(v)) for j,v in zip(row.indices,row.data)}
        while d:
            j=min(d)
            t=d[j]
            if j not in B:
                B[j]={i:v/t for i,v in d.items()};break
            for i,v in B[j].items():
                d[i]=d.get(i,0)-t*v
                if not d[i]:del d[i]
    return B

def round_solution(x,A,b):
    B=null_rows(A[b==0])
    for step in [1,2,4,8,16,32,64,128,256,512,1024,4096,65536,2**24]:
        y=[round(float(v)*step) for v in x]
        for j in sorted(B,reverse=True):
            y[j]=-sum(y[i]*v for i,v in B[j].items() if i!=j)
        L=lcm(*(v.denominator for v in y))
        z=[int(v*L) for v in y]
        if max(map(abs,z))>10**14:continue
        if ((A@np.array(z,dtype=np.int64))>=b).all():return z
    raise ValueError('rounding failed')

def solve(n,U):
    a,b,c=U; J=(0,a,a+b)
    group=list(perms(n,J))
    idx={};rows={};eq={}
    for w in words(n):
        q=Counter()
        for i in range(n):
            if i in J:continue
            m=mask(w,i)
            if (i,m) not in rows:
                key=min((p[i],sum(1<<p[j] for j in range(n) if (m>>j)&1)) for p in group)
                rows[i,m]=idx.setdefault(key,len(idx))
            q[rows[i,m]]+=1 if w[i-1]==w[(i+1)%n] else -1
        k=tuple(sorted((j,s)for j,s in q.items() if s))
        ok=int(not model(w,U))
        if k in eq and eq[k]!=ok:raise ValueError('model mismatch')
        eq[k]=ok
    i,j,v=zip(*[(i,j,v)for i,K in enumerate(eq)for j,v in K])
    A=coo_matrix((v,(i,j)),shape=(len(eq),len(idx))).tocsr()
    b=np.array(list(eq.values()))
    r=linprog(np.zeros(A.shape[1]),A_ub=-A,b_ub=-b,bounds=(None,None),method='highs-ipm')
    if r.status==2:
        print('unseparated',n,U,flush=True);return None
    if not r.success:raise ValueError((n,U,r.message))
    z=round_solution(r.x,A,b)
    entries=sorted((i,m,z[j]) for (i,m),j in rows.items() if z[j])
    print(n,U,len(entries),max(map(abs,z)),flush=True)
    return ['case '+' '.join(map(str,(n,*J)))]+[f'{i} {m} {v}' for i,m,v in entries]

if __name__=='__main__':
    cases=[]
    for n in (list(map(int,sys.argv[1:])) or range(5,13)):
        for a in range(1,n//3+1):
            for b in range(a,(n-a)//2+1):
                cases+=solve(n,(a,b,n-a-b)) or []
    path=Path('tmp/reflection.txt' if sys.argv[1:] else 'certificates/reflection.txt')
    path.write_bytes(('\n'.join(cases)+'\n').encode('ascii'))
