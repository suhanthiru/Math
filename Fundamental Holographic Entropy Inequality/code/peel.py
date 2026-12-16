"""Search for summands, and for exposed facets of known non-facets."""
from tightrank import *
from encode import masks
from closure import closure

def parts(n,k):
    a=[0]*k
    def rec(p,used):
        if p+used<k:return
        if p==0:
            yield tuple(a)
            return
        for t in range(min(k,used+1)):
            a[t]|=1<<(p-1)
            yield from rec(p-1,max(used,t+1))
            a[t]^=1<<(p-1)
    yield from rec(n,0)

def mmis(n):
    coord={m:i for i,m in enumerate(masks(n))}
    for P in parts(n+1,4):
        a,b,c=P[1:]
        v=np.zeros((1<<n)-1,dtype=np.int16)
        for m in (a,b,c,a+b+c):v[coord[m]]=-1
        for m in (a+b,a+c,b+c):v[coord[m]]=1
        yield v
def orbits(n):
    perm=list(it.permutations(range(4)))
    es=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
    look={m:i for i,m in enumerate(masks(n))}
    for p in perm:
        x=[0]+[1+es.index(tuple(sorted([p[u],p[v]]))) for u,v in es]+list(range(7,n))
        yield np.array([look[sum(1<<a for j,a in enumerate(x) if m>>j&1)] for m in masks(n)])

def analyse(tag):
    t=time.monotonic()
    q=np.array(read('tmp/comp'+tag+'.json.gz')['vector'])
    n=len(q).bit_length()
    R=np.load('tmp/rank_comp'+tag+'.npy')
    V=np.stack(list(mmis(n)))
    active=(V@R.T==0).all(axis=1)
    M=V[active]
    print(tag,'rank',len(R),'mmi',len(M),rank(M),'all',len(V),'sec',time.monotonic()-t,flush=True)
    perms=[p for p in orbits(n) if (q[p]==q).all()]
    unseen={}
    for z in M:
        key=min(tuple(z[P]) for P in perms)
        if key not in unseen:unseen[key]=[z,0]
        unseen[key][1]+=1
    print('orbits',len(unseen),flush=True)
    for z,ct in list(unseen.values())[:25]:
        p=q-z
        n,L,r=terms(p.tolist())
        print(ct,fmt(z),'A',int(np.abs(z[Mmask(n)]).sum()),'dom',size(L,False),'rhs',size(r),'closure',closure(p.tolist(),2000)[0],flush=True)
    np.save('tmp/peel'+tag+'.npy',M)
def Mmask(n):return (np.array(masks(n))&1)!=0

if __name__=='__main__':
    for tag in sys.argv[1:]:analyse(tag)
