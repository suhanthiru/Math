"""Price an 8-to-7 deletion constraint against a numerical dual.
No floating point answer is a proof. Use independently verified integer
seven-host scores and actual 8-deletion comparisons for upper bounds.
"""
from pathlib import Path
import numpy as np,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
from scipy import sparse
from scipy.optimize import linprog
start=time.monotonic()
def log(*a):print("%.2f"%(time.monotonic()-start),*a,flush=True)
def rows(file):
    z=np.memmap(file,dtype=np.dtype([('mask','<u8'),('sub','<u2',(8,))]),mode='r')
    return z['mask'],z['sub']
def projection(A,k):
    return sparse.csr_matrix((np.full(A.size,1/8),A.ravel().astype('i4'),np.arange(0,A.size+1,8)),shape=(len(A),k))
def price(name,file,scale=0.):
    z=np.load(name+'.npz')
    y=z['y'].copy()
    y/=sum(y);n=len(y)
    k=(y>0).sum()
    assert y[:k].min()>0
    slack=z['slack'].copy()
    u,v=rows(file)
    log('Q',len(v),'K',k,'mass',sum(y),'sample',v[:2])
    maxchild=v.max(axis=1)
    for l in [k,2500,3000,4000,5000,n]:
        active=v[maxchild<l]
        use=np.bincount(active.ravel(),minlength=n)>0
        log('through',l,'extensions',len(active),'used',int(use.sum()),'primal residual',float(y[~use].sum()))
    if scale<0:return
    if scale==0:
        a=v[maxchild<k]
        upper=np.full(k,1.)
    else:
        upper=1.+slack/scale
        a=v[(slack[v].sum(axis=1))<8*scale]
    A=projection(a,len(upper))
    log('LP',A.shape,A.nnz)
    # Improve the formal local objective at a fixed nonnegative y with a
    # correction r, -1<=r_i<=1+slack_i/scale. Omitted rows handled below.
    if scale==0:
        out=linprog(y[:k],A_ub=-A,b_ub=np.zeros(len(a)),bounds=(-1,1),method='highs')
    else:
        # Parameterize by r_i=slack_i/scale+u_i, with |u_i|<=1.
        out=linprog(y,A_ub=-A,b_ub=A@(upper-1),bounds=(-1,1),method='highs')
    assert out.success,out.message
    x=out.x+upper-1
    log('result',out.fun,'scaled',out.fun*scale,'zeros',sum(abs(x)<1.e-8),'active',sum(abs(A@x)<1.e-8),'neg',sum(x< -1.e-9))
    if scale==0:
        x=np.r_[x,7*np.ones(n-k)]
    log('all scores minimum',x[v].sum(axis=1).min())
    np.save(name+'-cut'+str(scale)+'.npy',x)
if __name__=='__main__':price(sys.argv[1],sys.argv[2],float(sys.argv[3]) if len(sys.argv)>3 else 0.)
