from wrank import *
from labels import size
from treecuts import witness
from lift import fmt
from projgraph import find
import itertools
def axes(p):
    U=np.load('tmp/wnext.npy')
    # use saved lattice if available
    if U.shape==(8,128):N=U
    else:N=ll(p.N)
    assert N.shape==(8,128)
    V=np.array([up(b) for b in N])
    print(N.shape,flush=True)
    return V
def go(tag,cap=80):
    p=Manager(tag);V=axes(p)
    target=np.array(masks(8))&1!=0
    E=np.eye(len(V),dtype=int)
    N=null(V[:,target].T)
    print('free excluding A',len(N),flush=True)
    U=ll(N)
    base=U@V
    queue=[]
    for coeff in itertools.product((-1,0,1),repeat=len(U)):
        if not any(coeff):continue
        w=np.asarray(coeff)@base
        a=np.abs(w).sum()
        v=p.q+w
        if a>46 or max(abs(v))>4:continue
        assert (v[target]==p.q[target]).all()
        assert math.gcd(*v)==1
        assert (np.array(p.R)@v==0).all()
        n,L,R=terms(v.tolist())
        total=size(L,False)
        if total>1800000:continue
        queue.append((total,coeff,v,size(R)))
    print('candidates',len(queue),flush=True)
    cuts=[s.tolist() for s in []]
    for i,(a,c,v,b) in enumerate(sorted(queue)[:cap]):
        v=v.tolist()
        if any(np.dot(v,s)<0 for s in cuts):continue
        rc=fast(v,cap=8100)
        if rc[0] is False:
            t,e=witness(v,rc)
            cuts.append(e)
            print(i,c,'tree',e@p.q,p.time(),flush=True)
            if not e@p.q and len(p.N):p.include(graph(8,t),False)
            continue
        if rc[0]:
            z=find(v,cap=4500,limit=0.9)
            if z:
                g,e,_=z
                print(i,c,'projection',e@p.q,p.time(),flush=True);cuts.append(e)
                if not e@p.q and len(p.N):p.include(g,False)
                continue
        w=dict(tag='V7p_corner',q=v,c=c,inputs=a,labels=b,closure=rc[0])
        with open(f'tmp/hlive_V7p_corner.jsonl','a') as f:print(json.dumps(w),file=f)
        print('survived',i,c,a,b,rc[0],rc[1][0],p.time(),flush=True)
if __name__=='__main__':go('V7p_star0:2')
