"""Three-slot dual SOS for the graph charging inequality, exploratory."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
from itertools import combinations_with_replacement as combos,product
import numpy as np
from scipy import sparse
import clarabel as cl
def solve(x,noise=0,verbose=False):
    n=len(x)
    L=2*n
    size=L*(L+1)//2
    d=n*size
    def ix(i,j,h):
        j,h=sorted((j,h))
        return i*size+h*(h+1)//2+j
    rows=[];rhs=[];lab=[]
    for i,j,k in combos(range(n),3):
        a,b,c=x[i],x[j],x[k]
        for p,q,r in product(range(2),repeat=3):
            if i==j and q>r or j==k and p>q:continue
            cost=sum(t*t/(1-t) for t in [a,b,c])+p+q+r-(int(bool(p+q+r))/(1-c))
            terms=[ix(i,2*j+p,2*k+q),ix(j,2*i+p,2*k+r),ix(k,2*i+q,2*j+r)]
            rows.append(terms+[d]);rhs.append(cost)
            lab.append((a,b,c,p,q,r))
    m=len(rhs)
    scale=np.tile([1 if j==k else 2**.5 for j in range(L) for k in range(j+1)],n)
    A=sparse.vstack([sparse.csc_matrix((np.tile([1.,1.,1.,-1.],m),(np.repeat(np.arange(m),4),np.ravel(rows))),shape=(m,d+1)),sparse.diags(-scale,0,shape=(d,d+1))],format='csc')
    c=np.r_[np.zeros(d),1.]
    if noise>0:
        for i in range(n):
            for j in range(L):c[ix(i,j,j)]=noise
    cfg=cl.DefaultSettings()
    cfg.verbose=verbose;cfg.max_threads=1;cfg.max_iter=100
    cfg.tol_gap_abs=cfg.tol_gap_rel=cfg.tol_feas=2e-10
    sol=cl.DefaultSolver(sparse.csc_matrix((d+1,d+1)),c,A,np.r_[rhs,np.zeros(d)],[cl.NonnegativeConeT(m)]+[cl.PSDTriangleConeT(L)]*n,cfg).solve()
    print('status',sol.status,'opt',sol.x[-1],sol.obj_val,sol.solve_time)
    z=np.array(sol.z[:m])
    print('used',sum(z>1e-5),sum(z>1e-8))
    for t in np.argsort(-z)[:15]:print(lab[t],z[t])
    G=np.array([[[sol.x[ix(i,j,k)] for j in range(L)] for k in range(L)] for i in range(n)])
    return G,sol
if __name__=='__main__':
    x=tuple(map(float,sys.argv[1:])) or (0,.1,.3,.6,.9)
    G,sol=solve(x)
    np.set_printoptions(linewidth=175,precision=4,suppress=True)
    for i,M in enumerate(G):
        print(i,x[i],np.linalg.eigvalsh(M))
        print(M)
