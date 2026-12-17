"""Search degree-eight rooted obstructions for the given pair kernel.
This is a numerical separation test. Exact verification is separate.
The trial controls are two-site antisymmetric observations times a
nonnegative polynomial in the root angle, with optional harmonics.
"""
import sys,time
import numpy as np, scipy.sparse as sp, scipy.linalg as la
from pathlib import Path
import clarabel as cb
from localize import Local,legs,factors,weight,zonal
from itertools import combinations
from support import BASE
def terms(d,full):
    # full=0 only odd under swapping x,y. 1 also even. 2 projected.
    for j in range(1+d//3 if full>=2 else 1):
        for sign in ([-1,1] if full else [-1]):
            for kind in ((0,3) if (d-3*j)%2==0 else (1,2)):
                cap=(d-3*j-int(kind).bit_count())//2
                if cap<int(sign==-1):continue
                t=Local(j,sign,cap,kind)
                t.fs=[q for q in t.fs if q[1]>=0]
                if t.fs:yield t

def basis(xs,items):
    # Cholesky calibration by the diagonal contributions only
    refxs=xs
    adjust=[];order=[]
    for u in items:
        n=len(u.fs)
        B=np.zeros((n,n))
        for k in (3,4):
            for t,U,r in legs(refxs,k):
                w=np.broadcast_to(weight(t,u.kind),t.shape)
                for V in U:
                    A=factors(t,V,u.parity,u.d,u.fs)
                    p=w*zonal(t,[V],None,u.k)
                    B+=A.T@(A*p[:,None])/len(t)
        L=la.inv(la.cholesky(B+np.eye(n)*1.e-11,lower=True))
        j,i=np.tril_indices(n)
        adjust.append((u,L,i,j))
        order.extend(i==j)
    return adjust,np.array(order,dtype=float)
def rows(X,k,adjust):
    xs=[np.empty((0,a)) for a in (0,1,3,6)]
    xs[k-1]=X
    B=[]
    for u,L,i,j in adjust:
        y=np.zeros((len(X),len(i)))
        for t,U,r in legs(xs,k):
            A=factors(t,U[0],u.parity,u.d,u.fs)@L.T
            w=np.broadcast_to(weight(t,u.kind)*zonal(t,U,r,u.k),t.shape)
            if k==3:y+=w[:,None]*A[:,i]*A[:,j]
            else:
                C=factors(t,U[1],u.parity,u.d,u.fs)@L.T
                y+=w[:,None]*(A[:,i]*C[:,j]+A[:,j]*C[:,i])
        B.append(y*np.where(i==j,1.,np.sqrt(2.)))
    return np.column_stack(B)
def search(src,d,full,tri,nselect,target,regs):
    Z=np.load(src)
    X=[np.empty((1,0)),np.empty((0,1)),Z['x3'],Z['x4']]
    U=list(terms(d,full));adj,e=basis(X,U)
    print('dims',[len(u.fs) for u in U],len(e),flush=True)
    q3=Z['y3']*1e6;q4=Z['y4']*1e6
    P=np.argsort(-q4)
    imax=min(len(P),nselect)
    Y=P[:imax]
    sort3=np.arange(len(q3)) if tri else np.empty(0,int)
    B=np.vstack(([rows(X[2][sort3],3,adj)] if tri else [])+[rows(X[3][Y[i:i+1024]],4,adj) for i in range(0,imax,1024)])
    R=np.r_[q3[sort3],q4[Y]]
    # Solve min t-mu*trace(Q)  s.t. B Q -t <= -R
    # The corresponding multipliers w satisfy B^T w >= mu I.
    scale=np.maximum(1.,np.abs(R)/50.)
    idx=np.r_[np.arange(len(sort3)),len(sort3)+np.arange(min(750,imax))]
    print('input',B.shape,'R',min(R),max(R),'initial',len(idx),flush=True)
    cfg=cb.DefaultSettings();cfg.verbose=False
    cfg.max_iter=180;cfg.max_threads=1
    cfg.tol_gap_abs=cfg.tol_feas=cfg.tol_gap_rel=3.e-9
    m=B.shape[1];P=sp.csc_matrix((m+1,m+1))
    for mu in regs:
        q=np.r_[-mu*e,1.]
        for step in range(10):
            t=time.time()
            A=np.column_stack((B[idx],-np.ones(len(idx))))/scale[idx,None]
            A=sp.vstack((A,-sp.eye(m,m+1)),format='csc')
            b=np.r_[-R[idx]/scale[idx],np.zeros(m)]
            cones=[cb.NonnegativeConeT(len(idx))]+[cb.PSDTriangleConeT(len(u.fs)) for u in U]
            sol=cb.DefaultSolver(P,q,A,b,cones,cfg).solve()
            w=np.maximum(0,np.array(sol.z[:len(idx)]))/scale[idx]
            v=np.asarray(sol.x)
            y=B@v[:-1]+R
            gap=np.max(y)-v[-1]
            print('test',mu,step,len(idx),sol.status,'sample',sol.obj_val,'avg',R[idx]@w,'mass',w.sum(),'raw',v[-1],gap,'t',time.time()-t,flush=True)
            if w.sum()>.9 and R[idx]@w>1.e-6:
                D=w@B[idx]
                p=0;lost=1.e6
                for u,L,i,j in adj:
                    V=np.zeros_like(L);V[i,j]=V[j,i]=D[p:p+len(i)]/np.where(i==j,1.,np.sqrt(2.))
                    p+=len(i)
                    lost=min(lost,la.eigvalsh(V)[0])
                print('minimum scaled eigenvalue',lost,flush=True)
                if lost>0:
                    allw=np.zeros(len(B));allw[idx]=w
                    np.savez(target,x3=X[2][sort3],x4=X[3][Y],w=allw,R=R,d=d,full=full)
                    print('CANDIDATE',target,flush=True)
                    return
            if gap<1.e-5:break
            bad=np.flatnonzero(y>v[-1]+1.e-5)
            nxt=np.unique(np.r_[idx,bad[np.argsort(-y[bad])[:350]]])
            if len(nxt)==len(idx):break
            idx=nxt
if __name__=='__main__':
    src,d,f,k,n,target=sys.argv[1:]
    search(src,int(d),int(f),int(k),int(n),target,[1.e-5,1.e-8])
