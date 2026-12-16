"""Optimization oracle on the face of a *valid* inequality q.
Maximize p . S over q-tight graphs by a linear program. Known q-contraction
and exact mincuts avoid any negative assertions based on floating arithmetic.
"""
from stars import *
from encode import vertices,pins,terms,dist
from verify import read
from lift import fmt
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from fractions import Fraction
from rank import flowcut
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options')
def reduction(cert,p):
    q=cert['vector']
    n,L,R=terms(q)
    assert cert['mode']=='real'
    k=cert['k']
    table={tuple(bool(c) for c in x):z for x,z in cert['table']}
    # Extra axes only for negative p terms not known to be cuts already.
    # All q terms are known minimum cuts on every tight graph.
    masks0=masks(n)
    left=[(m,1) for m,c,d in zip(masks0,q,p) if c>0 or (c==0 and d<0)]
    loc={m:i for i,(m,a) in enumerate(left)}
    iL=[loc[m] for m,a in L]
    X=list(vertices(left,'real'))
    index={x:i for i,x in enumerate(X)}
    Y=np.asarray([table[tuple(map(bool,[x[i] for i in iL]))] for x in X],np.int16)
    term=[index[x] for x in pins(n,left)]
    assert len(set(term))==n+1
    ax=[];e0=[];e1=[]
    for i,x in enumerate(X):
        for j,c in enumerate(x):
            if not c:continue
            y=x[:j]+(0,)+x[j+1:]
            u=index.get(y)
            if u is None:continue
            ax.append(j);e0.append(i);e1.append(u)
    e0=np.array(e0,np.int32);e1=np.array(e1,np.int32)
    ax=np.array(ax,np.int32)
    diff=Y[e0]-Y[e1]
    a=np.array([max(c,0)*k for c,d in zip(q,p) if c>0 or c==0 and d<0])[ax]
    tight=(np.abs(diff).sum(1)==a)
    assert (np.abs(diff).sum(1)<=a).all()
    e0=e0[tight];e1=e1[tight];ax=ax[tight];diff=diff[tight]
    cost=np.array([d for c,d in zip(q,p) if c>0 or c==0 and d<0],float)[ax]
    for r,(m,a) in enumerate(R):
        val=int(p[masks0.index(m)])
        if val:
            cost+=np.abs(diff[:,r])*(val/(k*a))
    extra=[(m,w) for m,c,w in zip(masks0,q,p) if c==0 and w>0]
    # signed saturation of flows corresponding to q RHS
    fixed=np.zeros((len(e0),len(R)+len(extra)),np.int8)
    fixed[:,:len(R)]=np.sign(diff)
    pos=np.zeros((len(X),len(R)+len(extra)),int)
    for i,t in enumerate(term):
        for j,(m,z) in enumerate(extra):pos[t,j+len(R)]=z*((m>>i)&1)
    return n,len(X),e0,e1,term,cost,fixed,pos

def network(z,limit=60,method='highs-ds',verbose=False):
    n,N,U,V,term,value,force,pos=z
    ne,nj=force.shape
    if verbose:print('nodes',N,'edges',ne,'flows',nj,'nonfixed',int((force==0).sum()),flush=True)
    # Each variable f runs from 0 to 2w, representing f-w on the edge.
    r,j=np.nonzero(force==0); nf=len(r)
    k=ne+nf
    sign=np.where(force,force,-1).astype(np.int8)
    obj=np.zeros(k)
    obj[:ne]=value
    gap=pos[U]-pos[V]
    obj[:ne]+=(gap*sign).sum(1)
    obj[ne:]=gap[r,j]
    rc=np.arange(N*nj).reshape(N,nj)
    ar=np.arange(ne*nj)//nj
    cons=coo_matrix((np.concatenate((sign.ravel(),-sign.ravel(),np.ones(nf),-np.ones(nf))),
             (np.concatenate((rc[U].ravel(),rc[V].ravel(),rc[U[r],j],rc[V[r],j])),
              np.concatenate((ar,ar,ne+np.arange(nf),ne+np.arange(nf))))),shape=(N*nj,k)).tocsr()
    use=np.ones(N,bool);use[term]=False
    eq=cons[np.repeat(use,nj)]
    # f <= 2w, and sum of capacities <= 1
    g=np.arange(nf)
    up=coo_matrix((np.r_[-2*np.ones(nf),np.ones(nf),np.ones(ne)],(np.r_[g,g,nf*np.ones(ne,int)],np.r_[r,g+ne,np.arange(ne)])),shape=(nf+1,k)).tocsr()
    b=np.zeros(nf+1);b[-1]=1
    sol=linprog(-obj,A_ub=up,b_ub=b,A_eq=eq,b_eq=np.zeros(eq.shape[0]),
                method=method,options=dict(time_limit=limit,threads=1,disp=False))
    if verbose:print('solver',sol.status,sol.fun,'iterations',sol.nit,flush=True)
    if sol.status or sol.fun>=-1e-8:return sol,None
    return sol,reconstruct(n,U,V,term,sol.x[:ne])
def reconstruct(n,U,V,term,w):
    keep=np.flatnonzero(w>1e-8)
    tab={j:i for i,j in enumerate(term)}
    qs=[Fraction(w[i]).limit_denominator(100000) for i in keep]
    m=math.lcm(*(q.denominator for q in qs))
    if m.bit_length()>55:return None
    E=[]
    for q,i in zip(qs,keep):
        u,v=U[i],V[i]
        E.append([tab.setdefault(int(u),len(tab)),tab.setdefault(int(v),len(tab)),int(q*m)])
    return dict(vertices=len(tab),edges=E)

def check(cert,p,limit=90,verbose=False):
    start=time.monotonic()
    data=reduction(cert,p)
    sol,G=network(data,limit=limit,verbose=verbose)
    if G:
        R=flowcut(G,data[0])
        q0=sum(a*b for a,b in zip(cert['vector'],R))
        p0=sum(a*b for a,b in zip(p,R))
        if verbose:print('graph',G['vertices'],len(G['edges']),q0,p0,'time',time.monotonic()-start,flush=True)
        assert q0==0 and p0>0
        return G,R
    return None,None
if __name__=='__main__':
    from peel import orbits,mmis
    for tag in sys.argv[1:]:
        cert=read('tmp/comp'+tag+'.json.gz')
        q=np.array(cert['vector']);n=len(q).bit_length()
        R=np.load('tmp/signals_'+tag+'.npy')
        perms=[p for p in orbits(n) if (q[p]==q).all()]
        seen=set()
        for m in mmis(n):
            if (R@m).any():continue
            key=min(tuple(m[p]) for p in perms)
            if key in seen:continue
            seen.add(key)
            print(tag,len(seen),fmt(m),flush=True)
            g,r=check(cert,m,limit=25,verbose=True)
            if g:
                with open('tmp/extra_'+tag+'.jsonl','a') as f:f.write(json.dumps(g)+'\n')
