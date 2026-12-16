"""Optional discovery of the sign theorem's integer multipliers.

The independent verifier sign_walks.py is exact. SciPy is only used here.
The optional integer arguments restrict the orders for an exploratory run.
The distributed certificate is replaced only when all cases are generated.
"""
from sign_walks import check, make_rows, CERT
from time import monotonic
import sys, gzip, json
import numpy as np
import scipy.optimize as so
import scipy.sparse as sp

def matrix(rows,n):
    i,j,v=zip(*((i,j,v) for i,row in enumerate(rows) for j,v in row.items()))
    return sp.coo_matrix((v,(i,j)),shape=(len(rows),n),dtype=float).tocsr()

def repair(words,eq,le,y,z):
    # Increase multipliers of prefix extension equalities to clear any
    # negative coefficient. Only shorter prefixes can become negative.
    for scale in (10**4,10**6,10**8,10**10):
        w=[round(scale*float(a)) for a in y]+[max(0,round(scale*float(a))) for a in z]
        t=[0]*len(words)
        prefix={}
        def add(i,row,amount):
            for j,a in row.items():
                t[j]+=a*amount
                if i<len(eq) and a>0:
                    prefix[j]=(i,a)
        for i,r in enumerate(eq+le):
            add(i,r,w[i])
        for j in reversed(range(7,len(words))):
            if t[j]>=0:
                continue
            i,a=prefix[j]
            d=(-t[j]+a-1)//a
            w[i]+=d
            add(i,eq[i],d)
        yield w

def solve(p):
    words,eq,le,pop=make_rows(p)
    groups=[{j:1 for j in range(7) if j//3==g} for g in range(3)]
    n=len(words)
    A=matrix(groups+eq,n+1)
    B=matrix([{**r,n:-1} for r in le],n+1)
    c=np.zeros(n+1)
    c[n]=1
    start=monotonic()
    sol=so.linprog(c,A_eq=A,b_eq=np.r_[pop,np.zeros(len(eq))],
                   A_ub=B,b_ub=np.zeros(len(le)),method='highs',
                   options={'threads':1})
    print(p,'optimum',sol.fun,'solver seconds',round(monotonic()-start,2),flush=True)
    if not sol.success or sol.fun<=1e-9:
        raise ArithmeticError(p,sol.message)
    y=-sol.eqlin.marginals[3:]
    z=-sol.ineqlin.marginals
    for w in repair(words,eq,le,y,z):
        try:
            check(p,w)
        except ValueError:
            continue
        return w
    raise ArithmeticError(p,'rounding failed')

def main():
    orders=list(map(int,sys.argv[1:])) or list(range(48,67))
    rows={p:solve(p) for p in orders}
    if sorted(rows)==list(range(48,67)):
        with CERT.open('wb') as out:
            with gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as f:
                f.write((json.dumps(rows,separators=(',',':'))+'\n').encode('ascii'))

if __name__=='__main__':
    main()
