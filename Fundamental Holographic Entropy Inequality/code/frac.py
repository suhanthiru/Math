"""Feasibility screen and exact rational postcheck for count contractions."""
from stars import *
from encode import pins,vertices,dist
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from verify import verify,read
from fractions import Fraction
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options')

def window(v,subset=None):
    from labels import costs
    n,L,R=terms(v)
    X=list(vertices(L,'real')) if subset is None else list(subset)
    Y=np.array(pins(n,R),int)
    d=costs(n,L,X)
    # derived bound w_{x,r} in [lo,hi]. For coincident pin coordinates,
    # any departure costs twice the distance out of the common box.
    m=len(X);r=len(R)
    lo=np.zeros((m,r),int)
    hi=np.tile(np.array([2*b for _,b in R]),(m,1))
    for i,j in it.combinations_with_replacement(range(n+1),2):
        detour=(d[:,i]+d[:,j]-np.abs(Y[i]-Y[j]).sum())[:,None]
        hi=np.minimum(hi,2*np.maximum(Y[i],Y[j])+detour)
        lo=np.maximum(lo,2*np.minimum(Y[i],Y[j])-detour)
    return X,lo,hi

def solve_lp(v,save=None,mode='highs',subset=None,limit=70,verbose=True,edgeonly=False):
    t=time.monotonic();n,L,R=terms(v)
    X,lo,hi=window(v,subset)
    if (lo>hi).any():return False
    index={x:i for i,x in enumerate(X)}
    mask=lo<hi
    ids=np.full_like(lo,-1)
    ids[mask]=np.arange(mask.sum())
    fixed=np.where(mask,0,lo)
    m=int(mask.sum());k=m
    nr=0;I=[];J=[];A=[];B=[]
    if subset is None or edgeonly:
        edges=[]
        for i,x in enumerate(X):
            for a,z in enumerate(x):
                if not z:continue
                j=index.get(x[:a]+(0,)+x[a+1:])
                if j is not None:edges.append((i,j,z))
        if edgeonly:
            for p in pins(n,L):
                edges.extend((i,index[p],dist(x,p)) for i,x in enumerate(X) if x!=p)
    else:edges=[(i,j,dist(x,X[j])) for i,x in enumerate(X) for j in range(i)]
    for i,j,d in edges:
        # fixed endpoint differences are constants; signs may be known.
        cap=2*d
        b=[]
        for r in range(len(R)):
            z=int(fixed[i,r]-fixed[j,r])
            a,c=int(ids[i,r]),int(ids[j,r])
            if a<0 and c<0:cap-=abs(z);continue
            if lo[i,r]>=hi[j,r]:sg=1
            elif lo[j,r]>=hi[i,r]:sg=-1
            else:sg=0
            if sg:
                cap-=sg*z
                if a>=0:b.append((a,sg))
                if c>=0:b.append((c,-sg))
            else:
                for s in (1,-1):
                    if a>=0:I.append(nr);J.append(a);A.append(s)
                    if c>=0:I.append(nr);J.append(c);A.append(-s)
                    I.append(nr);J.append(k);A.append(-1);B.append(-s*z);nr+=1
                b.append((k,1));k+=1
        if b:
            for a,s in b:I.append(nr);J.append(a);A.append(s)
            B.append(cap);nr+=1
        elif cap<0:
            if verbose:print('no fractional solution, fixed constants',flush=True)
            return False
    if verbose:print('LP',len(X),len(edges),m,k,nr,'setup',round(time.monotonic()-t,3),flush=True)
    if k:
        c=np.zeros(k)
        C=coo_matrix((A,(I,J)),shape=(nr,k)).tocsr()
        bounds=np.column_stack((np.r_[lo[mask],np.zeros(k-m)],np.r_[hi[mask],np.full(k-m,np.inf)]))
        o=linprog(c,A_ub=C,b_ub=B,bounds=bounds,method=mode,options=dict(time_limit=limit,threads=1))
        if verbose:print('status',o.status,o.nit,'sec',round(time.monotonic()-t,3),flush=True)
        if o.status!=0:return False if o.status==2 else None
        y=fixed.astype(float)
        y[mask]=o.x[:m]
    else:y=fixed
    z=y/2
    k=math.lcm(*(Fraction(float(w)).limit_denominator(5000).denominator for w in z.flatten()))
    if verbose:print('denominator',k if k.bit_length()<50 else k.bit_length(),flush=True)
    if k.bit_length()>48 or subset is not None:return True
    v0=np.rint(z*k).astype(np.int64).tolist()
    cert=dict(n=n,vector=v,k=k,mode='real',reduced=False,table=list(zip([[t*k for t in x] for x in X],v0)))
    try:ok=verify(cert)
    except ValueError:
        if verbose:print('rounding failed',flush=True)
        return True
    if verbose:print('cert checked',ok,flush=True)
    if save:
        import gzip
        Path(save).write_bytes(gzip.compress(json.dumps(cert,separators=(',',':')).encode(),mtime=0))
    return cert
def take(z):
    g=math.gcd(*z)
    return [int(a//g) for a in z]
if __name__=='__main__':
    from peel import orbits,vector
    q=np.array(read('tmp/compE0.json.gz')['vector'])
    m0=vector(7,'CD+CF+DF>=C+D+F+CDF')
    ms={tuple(np.array(m0)[p]) for p in orbits(7)}
    for k in [1,4]:
        m=np.stack(list(ms)[:k]).sum(0)
        for j in [1,2,3,4,6,12,100]:
            print('count',k,'den',j,flush=True)
            z=solve_lp(take(j*q-m),save=f'tmp/compE0_m{k}_{j}.json.gz')
            if z:break
