"""Ordinary local branching and five- and four-slot coefficient tests."""
from prefix5 import *

def general_shape(L,r,gauge=False):
    return raw_dim(L[:-1],r-int(gauge))+raw_dim((L[-1],),r)
def stabilizer(X,L,D):
    # Define the actual multiplier by averaging the supplied matrix.
    a=np.arange(len(X)).reshape(D)
    ids=[]
    for p in permutations(range(4)):
        if all(L[i]==L[p[i]] for i in range(4)):
            ids.append(a.transpose(p+(4,)).ravel())
    return sum(X[np.ix_(i,i)] for i in ids)/len(ids)
def extra(folder):
    z=np.load(folder/'extra.npz',allow_pickle=False)
    E={a:float(z[a]) for a in ['b','eta','cap']}
    assert E['eta']>=0 and E['b']>0 and E['cap']==.002096256
    for a,r in zip(('j','k','g','h','F4','F5'),(3,3,4,4,4,5)):
        K={}
        for i,t in enumerate(z[a+'labels']):
            L=parse(t)
            assert L not in K and L[:-1]==tuple(sorted(L[:-1]))
            H=z[a+'%d'%i]
            D=general_shape(L,r,a[0]=='F')
            assert H.dtype==np.float64 and H.shape==(prod(D),)*2 and np.all(np.isfinite(H))
            K[L]=stabilizer(H,L,D)
        E[a]=K
    return E

@cache
def branch_ix(L,r,gauge=False):
    # The embedding of each parent in the full block after sorting it.
    D=raw_dim(L,r)
    B=[prefix(len(l),r)[l] for l in L]
    if gauge:B[-1]={L[-1]:np.arange(D[-1],dtype='i4')}
    ans=[]
    for P in product(*B):
        j=sorted(range(4),key=lambda k:P[k])+[4]
        R=tuple(P[k] for k in j)
        x=np.zeros(1,dtype='i4')
        for t,k in enumerate(j):
            x=(x[:,None]+B[k][P[k]]*prod(D[k+1:])).ravel()
        ans.append((R,x))
    assert np.array_equal(np.sort(np.concatenate([ix for p,ix in ans])),np.arange(prod(D)))
    return ans

def qremove(F,r):
    # Project F by subtracting its average on the last qubit.
    # For each parent qubit matrix unit, the partial trace sums its
    # children with their ratios of representation dimensions.
    U={}
    K=prefix(2,r)
    for L,X in F.items():
        q=L[-1]
        m=len(model(2,r).groups[q])
        h=len(X)//m
        for b,j in K[q].items():
            v=(np.arange(h)[:,None]*m+j).ravel()
            T=L[:-1]+(b,)
            U[T]=U.get(T,0)+X[np.ix_(v,v)]*(dim(q)/(2*dim(b)))
    R={}
    for a in {L[:-1] for L in F}:
        for q,t in K.items():
            L=a+(q,)
            D=general_shape(L,r,True);m=D[-1];h=prod(D[:-1])
            X=F[L].copy() if L in F else np.zeros((m*h,m*h))
            for b,j in t.items():
                T=a+(b,)
                if T in U:
                    v=(np.arange(h)[:,None]*m+j).ravel()
                    X[np.ix_(v,v)]-=U[T]
            R[L]=X
    return R

def pair(L,r,U,F,V,gauge=False):
    # U^t (F tensor I) V with F given on sorted parents.
    Z=np.zeros((U.shape[1],V.shape[1]))
    for P,ids in branch_ix(L,r,gauge):
        if P not in F:continue
        A=U[ids,:].T.tocsr()
        B=V[ids,:].T.tocsr()
        if A.nnz and B.nnz:Z+=A@(B@F[P].T).T
    return sym(Z)/(9. if gauge else sqrt(162.))
def comp(A,B):
    return sym((A.T@B).toarray())
def tests(L,r,T,E):
    S=move(T,L,r)
    W=move(T,L,r,kind='W')
    H=move(T,L,r,kind='FW')
    Q=move(T,L,r,kind='Q')
    u,v=('j','k') if r==4 else ('g','h')
    y=dict(M=comp(T,W),
           gauge=pair(L,r,S,E['J'+str(r)],S,True),
           a=pair(L,r,S,E[u],H),
           b=pair(L,r,T,E[v],W),
           q=pair(L,r,T,E[v],Q))
    if r==4:y['c']=pair(L,r,S,E['j'],S)
    if r==5:y['c']=pair(L,r,S,E['lower'],S)
    return y
def make_extra(folder):
    E=extra(folder)
    for r in (4,5):E['J'+str(r)]=qremove(E['F'+str(r)],r)
    return E
def store_lower(folder):
    E=make_extra(folder);L0={};N={};B={}
    d=[cut(folder,4,i,'L') for i in range(4)]
    e=[cut(folder,4,i,'D') for i in range(4)]
    mf=symframes(folder,4)
    cap=E['cap']
    a=[]
    for L in all_labels(4):
        n=prod(raw_dim(L,4))
        v=tests(L,4,sp.eye(n,format='csr'),E)
        L0[L]=v['gauge']+v['a']+v['b']+sum(x[L] for x in d)
        N[L]=v['c']+2*v['q']+sum(z[L]-x[L] for z,x in zip(e,d))/cap+E['eta']*v['M']
        if L in mf:
            M=sym(E['g'].get(L,np.zeros_like(N[L])))-N[L]
            X=mf[L].T.tocsr()
            H=(X@(X@M).T)*E['b']/sqrt(162)
            a.extend(la.eigvalsh(H))
    print('lower multiplier extremes',min(a),max(a),flush=True)
    write_blocks(folder/'lower.npz',L0)
    write_blocks(folder/'coeff.npz',N)
    return L0,N
def upper_eq(folder):
    E=make_extra(folder)
    E['lower']=load_blocks(folder/'lower.npz')
    mf=symframes(folder,5)
    out=defaultdict(dict)
    s=perf_counter()
    a=[];b=[]
    for i,(L,T) in enumerate(mf.items()):
        v=tests(L,5,T,E)
        for k,w in v.items():out[k][L]=w
        a.extend(la.eigvalsh(-2*E['b']*v['q']))
        b.append(fn(v['M']))
        if i%50==0:print('upper eq',i,'secs',perf_counter()-s,flush=True)
    print('upper multiplier extremes',min(a),max(a),'M peak',max(b),'sec',perf_counter()-s,flush=True)
    for k,m in out.items():write_blocks(folder/('top_'+k+'.npz'),m)
if __name__=='__main__':
    folder=Path(sys.argv[1])
    store_lower(folder)
    upper_eq(folder)
