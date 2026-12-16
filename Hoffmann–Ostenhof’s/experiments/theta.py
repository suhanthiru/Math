"""Kempe conditional balances on a theta graph. Experimental LP."""
from collections import Counter
from functools import lru_cache
from itertools import permutations,product
from pathlib import Path
import sys
import numpy as np
import scipy.optimize as so
import scipy.sparse as sp

def paths(n,j):
    out=[(j,)]
    for _ in range(n-1):
        out=[w+(i,) for w in out for i in range(3) if i!=w[-1]]
    return out

def sym(size):
    return [(p,rev,1 if (p[1]-p[0])%3==1 else -1) for p in permutations(range(3))
       if all(size[i]==size[p[i]] for i in range(3)) for rev in [0,1]]

def coloring(size,nosingle=True):
    options=[]
    for i,n in enumerate(size):
        item=paths(n,i)
        options.append([(w,tuple(w.count(j) for j in range(3))) for w in item])
    for row in product(*options):
        if len({w[-1] for w,c in row})!=3:continue
        if nosingle and any(row[i][1][j]+row[(i+1)%3][1][j]==1
                            for i in range(3) for j in range(3)):continue
        yield tuple(w for w,c in row)

def generate(size,keep=False):
    syms=sym(size)
    idx={}
    @lru_cache(None)
    def canonical(i,j,D):
        orbit=[]
        for p,r,par in syms:
            k=p.index(i)
            l=size[i]-1-j if r else j
            v=tuple(D[a][::-1] if r else D[a] for a in p)
            sign=par if j in (0,size[i]-1) else 1
            orbit.append(((k,l,v),sign))
        b,c=min(orbit)
        if (b,-c) in orbit:return -1,0
        return idx.setdefault(b,len(idx)),c
    rows=set()
    for w in coloring(size):
        q=Counter()
        for h in range(3):
            D=tuple(bytes(a==h for a in t) for t in w)
            for i,P in enumerate(w):
                j=P.index(h) if h in P else 0
                for j,a in enumerate(P):
                    if a!=h:continue
                    before=P[j-1] if j>0 else w[(i+1)%3][0]
                    after=P[j+1] if j+1<len(P) else w[(i+1)%3][-1]
                    k,z=canonical(i,j,D)
                    q[k]+=z if before==after else -z
        rows.add(tuple(sorted((k,z) for k,z in q.items() if z)))
    entries=[(i,j,z) for i,row in enumerate(sorted(rows)) for j,z in row]
    i,j,z=zip(*entries)
    A=sp.csr_matrix((z,(i,j)),shape=(len(rows),len(idx)))
    return A,idx,canonical

def run(size):
    A,idx,canonical=generate(size)
    print(size,A.shape,A.nnz,flush=True)
    n,m=A.shape
    p=np.ones(n)
    sol=so.linprog(np.zeros(n),A_eq=sp.vstack([sp.csr_matrix(p),A.T]),b_eq=np.r_[1,np.zeros(m)],method='highs',options={'time_limit':240})
    print('primal',sol.message,flush=True)
    if sol.success:
        print('support',np.count_nonzero(sol.x),'residual',abs(A.T@sol.x).max(),flush=True)
        return
    z=so.linprog(np.zeros(m),A_ub=-A,b_ub=-p,bounds=(None,None),method='highs',options={'time_limit':240})
    print('dual',z.message,flush=True)
    if not z.success:return
    a=np.rint(z.x*100).astype('int64')
    print('y',abs(a).max(),(A@a).min(),flush=True)
    out=[]
    for (i,j,D),k in idx.items():
        if a[k]:out.append(f'{i} {j} '+','.join(d.hex() for d in D)+f' {a[k]}')
    Path('tmp/theta'+''.join(map(str,size))+'.txt').write_text('\n'.join(out))
if __name__=='__main__':
    run(tuple(map(int,sys.argv[1:])))
