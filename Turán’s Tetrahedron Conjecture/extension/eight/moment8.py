"""Eigenvalue test on the pair of flags extending six shared vertices."""
from price8 import *
from scipy import linalg
def objects(H,ch):
    E=[]
    for i,j,v,r,m in six(H):
        E.append(np.stack([r,ch[:,i],ch[:,j]],axis=1))
    R,A,B=np.stack(E,axis=1).transpose(2,0,1).reshape(3,-1)
    return R,A,B
def slice_root(R,A,B):
    pos=np.argsort(R)
    r=R[pos]
    splits=np.where(r[:-1]!=r[1:])[0]+1
    for ix in np.split(pos,splits):
        fields,ids=np.unique(np.r_[A[ix],B[ix]],return_inverse=True)
        a,b=np.split(ids,2)
        yield r[ix[0]],fields,ix//28,a,b
def matrix(n,x,y,z):
    M=np.bincount(x*n+y,weights=z,minlength=n*n).reshape(n,n)
    return .5*(M+M.T)
def price_rank1(n,x,y,z,niter=5):
    M=matrix(n,x,y,z)
    degree=M.sum(axis=1)
    d=1/np.sqrt(np.maximum(degree,1e-10))
    eq,Q=linalg.eigh(M*np.outer(d,d),check_finite=False)
    neg=eq< -1.e-10
    if neg.any():
        q=Q[:,neg]
        negmass=(M@(q*q)).sum()
        # Feasible PSD Gram matrix with diagonal <=1: project onto the
        # negative eigenspace of the unscaled matrix, or optimize signs.
        e,V=linalg.eigh(M,check_finite=False)
        m=V[:,e< -1.e-14].copy()
        candidates=np.column_stack((np.sign(q),np.sign(m)))
        v=candidates
        for i in range(n):
            v[i]=-np.sign(M[i]@v-M[i,i]*v[i])
        f=np.sum((M@v)*v,axis=0)
        best=v[:,f.argmin()]
        return e[0],e[e<0].sum(),min(0.,min(f)),negmass,best
    else:return 0.,0.,0.,0.,np.zeros(n)
def build(name,file,tag):
    z=np.load(name+'-dg'+tag+'.npz')
    n=len(z['h'])
    mask,sub=rows(file)
    sel=sub.max(axis=1)<n
    mask,sub=mask[sel],sub[sel]
    mu=z['mu']
    assert len(mu)==len(mask)
    use=mu>1.e-13
    h=mask[use];ch=sub[use]
    mu=mu[use]
    D=[]
    for r,keys,ix,a,b in slice_root(*objects(h,ch)):
        e,s,val,c,_=price_rank1(len(keys),a,b,mu[ix]/28)
        D.append((val,s,e,c,r,len(keys),len(ix)))
    for line in sorted(D)[:8]:log('test',line)
    log('aggregate',np.sum([r[:4] for r in D],axis=0),'roots',len(D),'max',max(x[5] for x in D))
if __name__=='__main__':build(*sys.argv[1:])
