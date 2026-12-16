"""Discover certificates by linear programming. No floating point is used in replay.

The solver is *not* trusted. The verifier checks full word lists, not just these
symmetry-reduced columns. Use Python 3.12, scipy 1.15.3, numpy 2.2.6.
"""
from collections import Counter
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack

def perms(n,free):
    for t in range(n):
        for sign in (1,-1):
            p=tuple((t+sign*i)%n for i in range(n))
            if {p[i] for i in free}==set(free):
                yield p

def words(n):
    def visit(s):
        if len(s)==n:
            if s[0]!=s[-1]: yield s
            return
        for i in range(3):
            if i!=s[-1]: yield from visit(s+(i,))
    yield from visit((0,1))

def mask(w,i):
    return sum(1<<j for j,a in enumerate(w) if a==w[i])

def system(n,free):
    group=list(perms(n,free))
    def canonical(i,m):
        return min(((p[i],sum(1<<p[j] for j in range(n) if (m>>j)&1))
                    for p in group))
    idx={}; allrows={}; eq=set()
    for w in words(n):
        q=Counter()
        for i in range(n):
            if i in free: continue
            row=(i,mask(w,i))
            if row not in allrows:
                z=canonical(*row)
                allrows[row]=idx.setdefault(z,len(idx))
            q[allrows[row]]+=1 if w[i-1]==w[(i+1)%n] else -1
        eq.add(tuple(sorted((j,v) for j,v in q.items() if v)))
    trip=[(i,j,v) for i,q in enumerate(sorted(eq)) for j,v in q]
    a,b,c=zip(*trip)
    A=coo_matrix((c,(a,b)),shape=(len(eq),len(idx))).tocsr()
    return A,allrows

def find(n,free):
    A,rows=system(n,free)
    # Minimize the sum of absolute values. Fully rational certificates
    # are obtained by rounding after scaling and checked exhaustively.
    k=A.shape[1]
    res=linprog(np.ones(2*k), A_ub=hstack([-A,A]), b_ub=-np.ones(A.shape[0]),method='highs')
    if not res.success: raise RuntimeError(str(res.message))
    z=res.x[:k]-res.x[k:]
    for r in range(1,n+4):
        weights=np.rint(z*r).astype(np.int64)
        b=A@weights
        if b.min()>0:break
    else: raise ValueError('insufficient margin')
    entries=sorted((i,m,int(weights[j])) for (i,m),j in rows.items() if weights[j])
    print(n,free,A.shape,len(entries),int(np.max(np.abs(weights))),int(b.min()),flush=True)
    return entries

def jobs(mode):
    for n in range(2,14):
        if mode=='basic': yield n,()
        elif mode=='sharp' and n%2==0: yield n,(0,)
        elif mode=='sharp':
            for d in range(1,n//2+1): yield n,(0,d)
        elif mode=='positions':
            if n%2==0:
                for d in range(1,n//2): yield n,(0,d)
            if 5<=n<=12: yield n,(0,1,2)
        else: raise ValueError(mode)

def main():
    for mode in sys.argv[1:] or ['basic','sharp','positions']:
        out=[]
        for n,free in jobs(mode):
            entries=find(n,free)
            out.append('case '+str(n)+''.join(' '+str(i) for i in free))
            out.extend(f'{i} {m} {v}' for i,m,v in entries)
        Path(f'certificates/{mode}.txt').write_bytes(('\n'.join(out)+'\n').encode('ascii'))

if __name__=='__main__':main()
