"""Discover tight witnesses by isolating one or more terminals."""
from orbitrank import *
from labels import size
from tightlp import network,reduction
from fastmed import fast
from treecuts import witness

def indices(n,drop):
    left=[x for x in range(n+1) if x not in set(drop)]
    h=len(left)-1
    names=masks(h)
    loc={t:i for i,t in enumerate(names)};loc[0]=len(names)
    def key(m):
        w=sum(1<<j for j,i in enumerate(left) if m>>i&1)
        return loc[w^((2<<h)-1) if w>>h else w]
    a=np.array([key(m) for m in masks(n)],int)
    return h,left,a
def project(v,d):
    h,left,a=indices(len(v).bit_length(),d)
    q=np.zeros(1<<h,int)
    np.add.at(q,a,v)
    return q[:-1].tolist()
def embed(g,n,drop):
    h,left,a=indices(n,drop)
    def t(i):return left[i] if i<=h else i+n-h
    return dict(vertices=g['vertices']+n-h,edges=[[t(i),t(j),w] for i,j,w in g['edges']])

def small(p):
    G=json.load(open('certificates/five_graphs.json'))
    n=p.n
    for d in it.combinations(range(n+1),n-5):
        q=np.array(project(p.q,d))
        _,_,a=indices(n,d)
        tab=[]
        h,R=actions(5)
        for g in G:
            x=np.array(flowcut(g,5))
            U=x[R]
            ok=np.flatnonzero(U@q==0)
            if not len(ok):continue
            W,ix=np.unique(U[ok],axis=0,return_index=True)
            X=np.column_stack([W,np.zeros(len(W),int)])[:,a]
            if np.abs(X-X@p.a.T@p.a).max()<1e-5:continue
            p.add(X,lambda i:embed(image(g,h[ok[ix[i]]]),n,d))
            print('isolated',d,flush=True)
def fromp(tag,t=None):
    q=hipvec(tag if tag!='halfVP' else "(V7'+P7)/2")
    p=Picker(tag+(t or 'd'),q)
    b=tag+('orb' if tag=='P7' else '')
    G=json.load(open(f'tmp/basis{b}.json'))['graphs']
    R=np.load(f'tmp/basis{b}.npz')['rows']
    p.add(R,lambda i:G[i])
    return p
def local(p):
    n=p.n
    for d in it.combinations(range(n+1),1):
        if len(p.G)>=126:break
        q=project(p.q,d)
        if not any(q):continue
        h,_,a=indices(n,d)
        R,g=trees(q)
        W=np.column_stack([R,np.zeros(len(R),int)])[:,a]
        p.add(W,lambda i:embed(g(i),n,d))
        print('drop',d,len(R),flush=True)

def go(tag):
    p=fromp(tag)
    small(p)
    local(p)
    p.save()
if __name__=='__main__':
    for t in sys.argv[1:]:go(t)
