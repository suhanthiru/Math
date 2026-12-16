"""Permuted graph pool for the P_7 face."""
from support import *
def actions(n=7):
    MM=M(n)
    B=np.zeros(2**(n+1),np.uint8)
    I=np.array(masks(n))
    B[I]=B[len(B)-1-I]=np.arange(len(I))
    X=np.asarray(list(it.permutations(range(n+1))),np.uint8)
    J=[]
    for block in np.array_split(X,80):
        j=((MM[:,block].transpose(1,0,2)) @ np.array([1<<i for i in range(n+1)],np.int16))
        Z=B[j]
        assert (np.sort(Z,axis=1)==np.arange(len(I))).all()
        J.append(Z)
    return X,np.vstack(J)
def image(g,p):
    return dict(vertices=g['vertices'],edges=[[int(p[i]) if i<len(p) else i,int(p[j]) if j<len(p) else j,w] for i,j,w in g['edges']])
def old():
    for tag in ('F7_tight_1','F7_tight_2','V7_tight','V7p_tight'):
        a=json.load(open('certificates/'+tag+'.json'))['graphs']
        if tag.startswith('V7'):a.append(json.load(open('certificates/'+tag.replace('tight','extra')+'.json')))
        r=json.load(open('records/'+tag.replace('tight','entropy')+'.json'))
        for g,s in zip(a,r):yield g,s

def run(tag='P7'):
    t=time.monotonic()
    v=hipvec(tag);n=7
    p=Picker(tag+'orb',v)
    R=np.load(f'tmp/basis{tag}.npz')['rows']
    G=json.load(open(f'tmp/basis{tag}.json'))['graphs']
    p.add(R,lambda i:G[i])
    P,J=actions()
    q=np.array(v,np.int32)
    stab=np.flatnonzero((q[J]==q).all(1))
    print('stab',len(stab),flush=True)
    p.add(R[:,J[stab]].reshape(-1,len(q)),lambda i:image(G[i//len(stab)],P[stab[i%len(stab)]]))
    pool={}
    for g,row in old():
        # Keep orbit representatives, duplicates harmless
        key=tuple(sorted(row))
        if key not in pool:pool[key]=(g,row)
    V=J.T
    print('orbit seeds',len(pool),flush=True)
    # For each tight relabeling generate the entropy vector, using p for old->new.
    for j,(g,row) in enumerate(list(pool.values())[::-1]):
        if len(p.G)==126:break
        U=np.asarray(row,np.int32)
        S=U[J]
        tight=np.flatnonzero(S@q==0)
        if not len(tight):continue
        if np.abs(S[tight]-S[tight]@p.a.T@p.a).max()<1e-5:continue
        # From a new mask I the bits at old position j are I[p[j]].
        p.add(S[tight],lambda i:image(g,P[tight[i]]))
        print(j,'sec',round(time.monotonic()-t,3),flush=True)
    p.save()
if __name__=='__main__':
    for name in sys.argv[1:] or ['P7']:run(name)
