"""Discover conditional degree multipliers for six-vertex roots.
The working set is never used as evidence without rational verification.
"""
from eight_price import *
from itertools import combinations
import math
def bit(*t):
    i,j,k=sorted(t)
    return math.comb(k,3)+math.comb(j,2)+i
def six(H):
    T=np.fromfile('mark.bin','<u4').reshape(-1,2)
    for i,j in combinations(range(8),2):
        v=[k for k in range(8) if k!=i and k!=j]
        off=np.zeros(len(H),'i4')
        for a,b,c in combinations(v,3):
            z=bit(v.index(a),v.index(b),v.index(c))
            off+=(((H>>bit(a,b,c))&1).astype('i4')<<z)
        g=T[off]
        yield i,j,v,g[:,0],g[:,1]
def coeffs(H,p):
    ij=np.empty((len(H),168),np.uint32)
    val=np.empty_like(ij,float)
    pos=0
    for i,j,v,r,m in six(H):
        for k,z in enumerate(v):
            ij[:,pos]=8*r+((m>>(3*k))&7)
            val[:,pos]=((H>>bit(i,j,z))&1)-p
            pos+=1
    keys,col=np.unique(ij,return_inverse=True)
    B=sparse.csr_matrix((val.ravel()/168,col.ravel(),np.arange(0,ij.size+1,168)),shape=(len(H),len(keys)))
    B.sum_duplicates();B.eliminate_zeros()
    return B,keys
def price8(name,file,cut=-1,ws=1.,cap=1.,penalty=1.e-10):
    z=np.load(name+'.npz')
    y=z['y'].copy()
    t=float(z['t'])
    y/=sum(y)
    if cut<0:cut=(y>0).sum()
    u,v=rows(file)
    sel=v.max(axis=1)<cut
    u,v=u[sel],v[sel]
    B,keys=coeffs(u,t)
    P=projection(v,cut)
    log('active',cut,'extensions',len(u),'scaled roots',len(keys),'c',B.nnz)
    d=len(keys)
    M=sparse.hstack([-P,B,-B],format='csr')
    c=np.r_[y[:cut],np.full(2*d,penalty)]
    lp=linprog(c,A_ub=M,b_ub=np.zeros(len(u)),method='highs',
               bounds=[(-1,cap)]*cut+[(0,ws)]*(2*d),options={'dual_feasibility_tolerance':1.e-9,'primal_feasibility_tolerance':1.e-9})
    assert lp.success,lp.message
    r=lp.x[:cut]
    w=lp.x[cut:cut+d]-lp.x[cut+d:]
    mu=-lp.ineqlin.marginals
    unmatched=y[:cut]-P.T@mu
    log('price',r@y[:cut],'y@0',sum(y[:cut][r< -0.999]),'w_linf',abs(w).max(),'w_l1',abs(w).sum(),'used',sum(abs(w)>1.e-8),'nonzero r',sum(abs(r)>1.e-8))
    log('residual',(B@w-P@r).max(),'active mu',sum(mu>0),'unmatched',np.linalg.norm(unmatched,1),'resid stationarity',np.linalg.norm(B.T@mu,1),'obj',lp.fun)
    np.savez(name+'-dg'+str(cut)+'x'+str(ws)+'.npz',h=z['h'][:cut],mu=mu,w=w,r=r,keys=keys,t=t)
if __name__=='__main__':
    price8(sys.argv[1],sys.argv[2],int(sys.argv[3]),*map(float,sys.argv[4:]))
