"""Test exact-size counting inequalities on a numerical quadruple measure.

These statistical diagnostics use float64. Negative values guide the next run.
The final proof, if any, needs independent verification.
"""
from support import *
from math import comb
import sys
def starcols(X):
    E=list(combinations(range(4),2))
    return np.asarray([X[:,[j for j,e in enumerate(E) if i in e]] for i in range(4)])
def distribution(X,w):
    return starcols(X).reshape(-1,3),np.tile(w,4)/(4*w.sum())
def ranges(Y,v,grid):
    # Probability of all r entries inside each interval in random ordered draws.
    # Sum over r-subsets of the 3 columns. Use the min/max histogram for each subset.
    n=len(grid)
    T=[]
    for r in (1,2,3):
        H=np.zeros((n,n))
        for I in combinations(range(3),r):
            a=Y[:,I].min(axis=1); b=Y[:,I].max(axis=1)
            j=grid.searchsorted(a,side='right')-1;k=grid.searchsorted(b,side='left')
            ix=(j>=0)&(k<n)
            np.add.at(H,(j[ix],k[ix]),v[ix])
        C=np.cumsum(np.cumsum(H[::-1,:],0)[::-1,:],1)/comb(3,r)
        T.append(C)
    return T
def inequalities(X,w,N=43,U=None,step=.005,show=10):
    if U is None:U=N-1
    Y,v=distribution(X,w)
    grid=np.linspace(-1.,.5,round(1.5/step)+1)
    grid=np.round(grid,10)
    H=ranges(Y,v,grid)
    m=N-1
    u=H[0]*m;b=H[1]*(m*(m-1));c=H[2]*(m*(m-1)*(m-2))
    worst=[]
    for k in range(U):
        # Q=(D-k)(D-k-1); R=D Q.
        Q=b-2*k*u+k*(k+1)
        R=c+(2-2*k)*b+k*(k-1)*u
        for kind,Z in [('Q',Q),('DQ',R),('UQ',U*Q-R)]:
            i,j=np.unravel_index(np.argmin(Z),Z.shape)
            if Z[i,j]<-1.e-7:
                worst.append((float(Z[i,j]),kind,k,*map(float,[grid[i],grid[j],u[i,j],b[i,j],c[i,j]])))
    print('integer count violations',len(worst),'of',U*3)
    for z in sorted(worst)[:show]:print(*[round(x,7) if isinstance(x,float) else x for x in z])
    print('contacts',u[-1,-1],b[-1,-1],c[-1,-1])
    return sorted(worst)

def conditional(X,w,N=43,thresholds=None):
    # For an ordered pair (x,y), count z != x,y selected by thresholds on (xz,yz).
    # The weight can condition on the root's inner product.
    E=list(combinations(range(4),2))
    def e(i,j):return E.index(tuple(sorted((i,j))))
    ids=[]
    for i,j in permutations(range(4),2):
        a,b=[t for t in range(4) if t not in (i,j)]
        ids.append((e(i,j),e(i,a),e(j,a),e(i,b),e(j,b)))
    t,p,q,r,s=np.vstack([X[:,ix] for ix in ids]).T
    W=np.tile(w,12)
    W/=W.sum()
    bins=np.r_[np.round(np.linspace(-1.,.5,151),6),.500001]
    loc=bins.searchsorted(t,side='right')-1
    def sm(q):
        return np.r_[0.,np.cumsum(np.bincount(loc,W*q,minlength=len(bins)-1))]
    denom=sm(1.)
    if thresholds is None:thresholds=np.round(np.linspace(-1.,.5,61),6)
    res=[]
    for test,a,b in [('directed',p,r),('common',np.minimum(p,q),np.minimum(r,s)),('either',np.maximum(p,q),np.maximum(r,s)),('difference',abs(p-q),abs(r-s))]:
        best=0.
        for u in thresholds:
            x=a>=u;y=b>=u
            e1=(N-2)*.5*sm(x.astype(float)+y)
            e2=(N-2)*(N-3)*sm(x&y)
            # For each k choose the worst interval by a one-dimensional prefix scan.
            J=np.arange(N-2)[:,None]
            Q=e2-2*J*e1+J*(J+1)*denom
            dest=np.minimum.accumulate(Q[:,::-1],axis=1)[:,::-1]
            diff=dest-Q
            val=float(diff.min())
            if val<best:
                k,i=map(int,np.unravel_index(diff.argmin(),diff.shape))
                j=i+int(Q[k,i:].argmin())
                best=val
                res.append((best,test,float(u),k,float(bins[i]),float(bins[j]),float(denom[j]-denom[i])))
    for key in {u[1] for u in res}:print('edge count',min(x for x in res if x[1]==key))
    return res

def read_table(name):
    f=np.load(BASE/'scratch'/(name+'.npz'))
    X=f['x4']
    return X,f['w'][-len(X):]
if __name__=='__main__':
    for name in sys.argv[1:]:
        print(name)
        X,w=read_table(name)
        inequalities(X,w)
        conditional(X,w)
