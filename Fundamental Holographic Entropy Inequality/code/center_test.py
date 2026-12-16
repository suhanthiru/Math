"""Necessary test by centered projections of superbalanced candidate lifts."""
from stars import *
from screen import samples,lv
from frac import window, take
from encode import pins
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def interval(v,a,o):
    n=len(v).bit_length()
    full=(1<<(n+1))-1
    names=[a]+[i for i in range(n+1) if i!=a and i!=o]
    r={m:0 for m in masks(n)}
    for m,q in zip(masks(n),v):
        if m>>o&1:m^=full
        if m>>a&1:r[sum(1<<j for j,i in enumerate(names) if m>>i&1)]=q
    return take(list(r.values()))
def centered_lp(v,limit=25,verbose=True):
    n,L,R=terms(v)
    t=time.monotonic()
    X,lo,hi=window(v)
    assert all(sum(x)==sum(y) for x,y in zip(pins(n,L),pins(n,R)))
    X0=np.array(X)
    # forced coordinates due to below or above a pin
    for u,z in zip(pins(n,L),pins(n,R)):
        a=np.array(z)
        lo=np.maximum(lo,np.all(X0>=u,axis=1)[:,None]*(2*a))
        mask=np.all(X0<=u,axis=1)
        hi[mask]=np.minimum(hi[mask],2*a)
    if (lo>hi).any():return False
    m=len(X);ix={x:i for i,x in enumerate(X)}
    mask=(lo!=hi)
    nums=np.full_like(lo,-1)
    k=int(mask.sum())
    nums[mask]=np.arange(k)
    fixed=np.where(mask,0,lo)
    Eq=coo_matrix((np.ones(k),(np.nonzero(mask)[0],np.arange(k))),shape=(m,k)).tocsr()
    bb=2*X0.sum(1)-fixed.sum(1)
    I=[];J=[];A=[];B=[]
    for i,x in enumerate(X):
        for a,c in enumerate(x):
            if not c:continue
            j=ix.get(x[:a]+(0,)+x[a+1:])
            if j is None:continue
            for r in np.flatnonzero(hi[j]>lo[i]):
                if lo[j,r]>hi[i,r]:return False
                if mask[i,r]:I.append(len(B));J.append(nums[i,r]);A.append(-1)
                if mask[j,r]:I.append(len(B));J.append(nums[j,r]);A.append(1)
                B.append(fixed[i,r]-fixed[j,r])
    if not k:return not bb.any()
    ineq=coo_matrix((A,(I,J)),shape=(len(B),k)).tocsr()
    bounds=np.column_stack((lo[mask],hi[mask]))
    sol=linprog(np.zeros(k),A_ub=ineq,b_ub=B,A_eq=Eq,b_eq=bb,bounds=bounds,
                method='highs-ipm',options={'threads':1,'time_limit':limit})
    if verbose:print('LP',len(X),k,len(B),sol.status,sol.nit,'sec',round(time.monotonic()-t,3),flush=True)
    return sol.success if sol.status in (0,2) else None

def main():
    from labels import size
    for name,z in sorted(samples(),key=lambda q:q[0],reverse=True):
        p=lv(hipvec('F7'),z[:20],z[20:])
        groups=[]
        for a,o in it.combinations(range(9),2):
            f=interval(p,a,o)
            n,L,R=terms(f)
            groups.append((size(L,False),a,o,f))
        print(name,'sizes',[e[0] for e in sorted(groups)],flush=True)
        if len(sys.argv)>1 and name not in sys.argv[1:]:continue
        for cnt,a,o,f in sorted(groups,key=lambda e:0 if e[1:3]==(0,8) else e[0]):
            if cnt>2400:continue
            ok=centered_lp(f,limit=12)
            print(name,a,o,cnt,ok,flush=True)
            if ok is False:break
if __name__=='__main__':main()
