"""Optional generation of a small rational exchange certificate."""
from exchange_basis import table,pack
import clarabel as cb
import numpy as np
import scipy.linalg as la
from scipy import sparse as sp
import flint as f
from pathlib import Path

def solve(G,B,t):
    n,m=G.shape
    scales=[];diag=[];cones=[cb.ZeroConeT(m-1)]
    for block in B:
        a,b=np.tril_indices(len(block))
        scales.extend([max(1,la.norm(block)/np.sqrt(len(block)))]*len(a))
        diag.extend((a==b).astype(float))
        cones.append(cb.PSDTriangleConeT(len(block)))
    diag=np.array(diag)
    scale=np.array(scales)*np.where(diag,1.,np.sqrt(2.))
    M=G[:,1:]/scale[:,None]
    L=la.norm(M,axis=0)
    A=np.vstack([np.column_stack([(M/L).T,np.zeros(m-1)]),np.column_stack([-np.eye(n),diag])])
    u=256
    v=t[1:]/L/u
    settings=cb.DefaultSettings()
    settings.max_threads=1;settings.verbose=False
    settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1.e-10
    solution=cb.DefaultSolver(sp.csc_matrix((n+1,n+1)),np.r_[np.zeros(n),-1.],sp.csc_matrix(A),np.r_[v,np.zeros(n)],cones,settings).solve()
    z=np.array(solution.x[:-1])*u/scale
    print('status',solution.status,'margin %.8g'%solution.x[-1],'residual',max(abs(G.T@z-t)),'size',abs(z).max(),flush=True)
    return z,solution.x[-1]

def correct(z,G,t):
    B=1<<34
    n,m=G.shape
    H=G[:,1:]/np.maximum(1,la.norm(G[:,1:],axis=1))[:,None]
    I=la.qr(H.T,pivoting=True,mode='economic')[2][:m-1]
    X=f.fmpz_mat(G[I,1:].T.tolist())
    y=np.round(z*B).astype(np.int64)
    w=f.fmpz_mat((B*t[1:].astype(object)-G[:,1:].T@y.astype(object))[:,None].tolist())
    d=abs(X.det())
    res=X.solve(w)
    y=[d*int(a) for a in y]
    for i,p in enumerate(I):y[p]+=f.fmpz(res[i,0].p*(d//res[i,0].q))
    assert all(sum(a*int(b) for a,b in zip(y,g))==d*B*int(s) for g,s in zip(G.T,t))
    return [int(d*B)]+list(map(int,y))
def create():
    (P,D,V),names,blocks=table()
    G=pack(blocks)
    print('table',G.shape)
    specs=[(1,0,9),(15,7,42),(81,40,160)]
    lines=[]
    for a,b,c in specs:
        t=a*256*P-b*16*D-c*V
        z,r=solve(G,blocks,t)
        if r<=1.e-9:continue
        y=correct(z,G,t)
        lines.append(' '.join(map(str,[a,b,c]+y)))
    print('created',len(lines))
    if lines:Path('exchange.txt').write_text('\n'.join(lines)+'\n',encoding='ascii')

if __name__=='__main__':create()
