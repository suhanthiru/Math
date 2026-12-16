"""Discovery SDP. Is a graph cover charged to assigned vertices controlled by its edge count?"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
import numpy as np
from scipy import sparse
import clarabel as cb
from itertools import combinations_with_replacement,product
def run(u):
    u=np.array(u,dtype=float);n=len(u);h=1+u;c=u*u/h
    host=[(x,y,z,a,b,d) for x,y,z in combinations_with_replacement(range(n),3) for a,b,d in product(range(2),repeat=3)]
    m=len(host);w=[];K=np.zeros((n,2*n,2*n,m))
    for i,(x,y,z,a,b,d) in enumerate(host):
        A=sum([a,b,d]);w.append(A+c[x]+c[y]+c[z]-h[z]*(A>0))
        for I,j,k in [(x,2*y+a,2*z+b),(y,2*x+a,2*z+d),(z,2*x+b,2*y+d)]:K[I,j,k,i]+=.5;K[I,k,j,i]+=.5
    j,i=np.tril_indices(2*n);l=len(j)
    A=sparse.vstack([sparse.csc_matrix(np.ones((1,m))),-sparse.eye(m)]+[-sparse.csc_matrix(D[j,i,:]*np.where(i==j,1,np.sqrt(2))[:,None]) for D in K],format='csc')
    b=np.zeros(A.shape[0]);b[0]=1
    cones=[cb.ZeroConeT(1),cb.NonnegativeConeT(m)]+[cb.PSDTriangleConeT(2*n) for _ in range(n)]
    settings=cb.DefaultSettings();settings.max_threads=2
    settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1e-10;settings.verbose=False
    sol=cb.DefaultSolver(sparse.csc_matrix((m,m)),np.asarray(w),A,b,cones,settings).solve()
    print(u,sol.obj_val,sol.status)
    if sol.obj_val<-1e-7:
        print([(host[t],round(sol.x[t],5)) for t in np.argsort(sol.x)[-12:]])
    zz=sol.z[1+m:];B=[]
    for k in range(n):
        T=np.zeros((2*n,2*n))
        T[i,j]=T[j,i]=zz[l*k:l*(k+1)]/np.where(i==j,1,np.sqrt(2))
        B.append(T)
        if n<=4:
            print('root',u[k],np.linalg.eigvalsh(T).round(5))
            print(T.round(4))
    np.savez('small-shadow-'+str(n)+'.npz',host=host,tables=B,u=u,x=sol.x)
if __name__=='__main__':
    if len(sys.argv)>1:run([float(v) for v in sys.argv[1:]])
    else:
        for vals in [[0,1],[0,.5,1],[0,.2,1,4],[0,.1,.3,.5,.7,1],[0,.1,.4,1,4,20]]:run(vals)
