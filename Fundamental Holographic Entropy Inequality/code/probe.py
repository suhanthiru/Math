"""Explore geodesic intervals with artificial endpoints and sparse demands."""
from projgraph import *
from math import gcd

def order(P,lo=6,hi=13,axis=None):
    n,L,R,F,G,_=P
    ids=range(len(F)) if axis is None else axis
    for p in ids:
        if p<0 or p>=len(F):continue
        A=F^F[p];B=G^G[p]
        take=((A.sum(1)==B.sum(1))&(np.count_nonzero(A,1)>=lo)&(np.count_nonzero(A,1)<=hi))
        if axis is None:take[p:]=False
        for j in np.flatnonzero(take):
            yield int(p),int(j)

def boost(v,p,q,P,cap=8000,limit=2):
    c=condition(v,p,q,P)
    if not c:return
    L,R,D,U=c
    if not len(D):return
    # Use only the projections which carry a nontrivial constraint plus
    # enough grid points to enforce comparability. Run the full test if small.
    N=size(L,False);K=len(R)
    if not K or K*N>cap:return
    ok,E,x=solve(L,R,D,limit=limit)
    if ok is False:
        a=witness(v,p,q,P,limit=3*limit)
        if a:return a
    return ok
def scan(v,cap=16000,howmany=120,limit=70,seed=0,verbose=True):
    t=time.monotonic()
    P=profile(v)
    if not P:return
    n,L,R,F,G,T=P
    pairs=list(order(P,6,13))
    if verbose:print('endpoints',len(F),'possibilities',len(pairs),flush=True)
    rng=np.random.default_rng(seed)
    ids=rng.permutation(len(pairs))
    cnt=0
    for j in ids:
        if time.monotonic()-t>limit or cnt>=howmany:break
        p,q=pairs[j]
        if p<=n and q<=n:continue
        z=boost(v,p,q,P,cap=cap)
        if isinstance(z,tuple):
            if verbose:print('refuted',p,q,cnt,z[0]['vertices'],z[-1],'sec',round(time.monotonic()-t,2),flush=True)
            return z
        if z:cnt+=1
    if verbose:print('unknown',cnt,'sec',round(time.monotonic()-t,2),flush=True)

def load(i):
    f,j=i.split(':')
    return json.loads(Path(f'tmp/hlive_{f}.jsonl').read_text().splitlines()[int(j)])['q']
if __name__=='__main__':
    for z in sys.argv[1:]:
        v=load(z)
        a=scan(v,limit=110)
        if a:
            Path('tmp/probe_'+z.replace(':','_')+'_negative.json').write_text(json.dumps(dict(vector=v,graph=a[0],entropy=a[1])))
