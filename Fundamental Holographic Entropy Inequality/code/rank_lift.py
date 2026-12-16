"""Extract tight graph candidates for a sign-coherent extension of F7.
The final witnesses are checked from scratch, without using this generator.
"""
from fastmed import *
from treecuts import evaltree,graph
from lift_rank import coords
from rank import flowcut,basis
from tightrank import starset,graphstar,rank,pick
from verify import require
from lift import fmt
from encode import masks

def original_graphs():
    def rename(x):return x if x<7 else x+1
    a=json.load(open('certificates/F7_tight_1.json'))['graphs']
    return [dict(vertices=g['vertices']+1,edges=[[rename(i),rename(j),w] for i,j,w in g['edges']]) for g in a]

def pool(v,stars=True):
    n=8
    rc,(k,P,parents)=fast(v,verbose=True)
    assert rc
    T=[];sz=[]
    for i,r in enumerate(parents):
        T.append(i if r is None else tuple(T[j] for j in r))
        sz.append(0 if r is None else 1+sum(sz[j] for j in r))
    F=[];A=[]
    for f in T:
        x,a=evaltree(n,f);F.append(x);A.append(a)
    F=np.stack(F);A=np.stack(A)
    assert not (A@np.array(v)).any()
    pairs=[(i,j) for i,(a,b) in enumerate(P) for j in range(i) if (a^P[j][0]).bit_count()==(b^P[j][1]).bit_count()]
    refs=[(sz[i]+sz[j],0,i,j) for i,j in pairs]
    I,J=np.array(pairs,dtype=np.int32).T
    R=A[I]+A[J]+(F[I]^F[J])
    assert not (R@np.array(v)).any()
    if stars:
        W,S=starset(8,3,16)
        tight=S@np.array(v,dtype=np.int16)==0
        refs.extend((1,1,tuple(x),None) for x in W[tight])
        R=np.vstack([R,S[tight]])
    def model(i):
        _,kind,u,w=refs[i]
        if kind==1:return graphstar(n,u)
        return graph(n,(T[u],T[w]))
    return R,refs,model
def minimal(v,save):
    n=8; t=time.monotonic()
    R,refs,model=pool(v)
    D=coords(n)(R)
    print('rows',D.shape,'rank',rank(D),'time',time.monotonic()-t,flush=True)
    order=sorted(range(len(refs)),key=lambda j:refs[j][0])
    good=[]
    for m in sorted(set(q[0] for q in refs)):
        subset=[j for j in order if refs[j][0]==m]
        for offset in range(0,len(subset),800):
            candidates=subset[offset:offset+800]
            if good:
                B=D[good].astype(float)
                Q=np.linalg.qr(B.T,mode='reduced')[0]
                V=D[candidates].astype(float)
                extra=V-V@Q@Q.T
            else:extra=D[candidates]
            add=pick(extra,tol=1e-6)
            good.extend(candidates[k] for k in add)
            if len(good)==128:break
        print('at',m,'bulk',len(good),'sec',round(time.monotonic()-t,2),flush=True)
        if len(good)==128:break
    assert len(basis(D[good].astype(int).tolist())[0])==len(good)
    G=[model(i) for i in good]
    print('verifying',len(G),'vertices',sum(g['vertices'] for g in G),'edge count',sum(len(g['edges']) for g in G),flush=True)
    H=[flowcut(g,n) for g in G]
    assert np.array_equal(R[good],np.array(H))
    Rprior=json.load(open('records/F7_entropy_1.json'))
    old=[]
    for row in Rprior:
        m=dict(zip(masks(7),row));m[0]=0
        old.append([m[i&127] for i in masks(8)])
    allrows=old+H
    for p in (1000003,1000033):
        I,_=basis(allrows,p)
        print('rank',p,len(I),'sec',round(time.monotonic()-t,2),flush=True)
    assert all(sum(x*y for x,y in zip(v,h))==0 for h in allrows)
    obj=dict(parties=8,vector=v,graphs=G)
    Path(f'tmp/{save}_extra.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
    return G
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if Path(f'tmp/{tag}.json').is_file():q=json.load(open(f'tmp/{tag}.json'))
        else:
            z=dict(samples())[tag];q=lv(hipvec('F7'),z[:20],z[20:])
        minimal(q,tag)
