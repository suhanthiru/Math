"""Find integer tests for three side edges on short paths. Discovery only."""
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def columns(n):
    for steps in product((1,2),repeat=n-2):
        w=[1,2]
        for d in steps:w.append((w[-1]-1+d)%3+1)
        yield w

def block(n):
    R={}
    W=list(columns(n)); data=[]
    for j,w in enumerate(W):
        for i in range(1,n-1):
            row=(i,sum(1<<k for k,c in enumerate(w) if c==w[i]))
            data.append((j,R.setdefault(row,len(R)),1 if w[i-1]==w[i+1] else -1))
    x,y,z=zip(*data)
    return coo_matrix((z,(x,y)),shape=(len(W),len(R))).tocsr(),W,R

def weights(M):
    r=linprog(np.zeros(M.shape[1]),A_ub=-M,b_ub=-np.ones(M.shape[0]),
              bounds=(None,None),method='highs-ipm')
    if not r.success:raise ValueError(r.message)
    for t in (1,2,4,8,16,32,64,128,256,512,1024,65536):
        z=np.rint(t*r.x).astype(np.int64)
        if min(M@z)>0:return z
    raise ValueError('rounding failed')

def main():
    lines=[]
    for n in range(4,12):
        A,W,R=block(n)
        for a in range(1,(n-2)//2+1):
            J=(0,a,n-2)
            M=A[[len({w[i]^w[i+1] for i in J})>1 for w in W]]
            z=weights(M)
            print(n,a,M.shape,sum(z!=0),max(abs(z)),min(M@z),min(A@z),flush=True)
            lines.append(f'case {n} {a}\n')
            lines.extend(f'{i} {m} {z[j]}\n' for (i,m),j in sorted(R.items()) if z[j])
    Path('certificates/spokes.txt').write_bytes(''.join(lines).encode('ascii'))

if __name__=='__main__':main()
