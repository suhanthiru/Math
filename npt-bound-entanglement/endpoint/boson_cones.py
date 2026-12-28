"""Four boson replicas coupled to a qubit. Orthonormal invariant moments."""
from fusion_boson import *
import os

def iz(types):
    return tuple(1 if t>0 else -1 for t in types)
def basis_ids(d,n,r,pt=()):
    return grouped(d,tuple(-n if i in pt else n for i in range(r)))
@cache
def pair_swap(d,types,k):
    a=types[k];b=types[k+1]
    new=types[:k]+(b,a)+types[k+2:]
    V=grouped(d,types);W=grouped(d,new)
    zero=(0,)*d
    out={}
    for l,g in V.items():
        I={w:j for j,w in enumerate(W[l])}
        M=np.zeros((len(g),len(g)))
        for j,p in enumerate(g):
            v=p[k-1] if k else zero
            R=[u for u,_ in paths(v,(a,b),p[k+1])]
            S=[u for u,_ in paths(v,(b,a),p[k+1])]
            C=fused(v,a,b,p[k+1])
            h=R.index(p[k])
            for i,w in enumerate(S):M[I[p[:k]+(w,)+p[k+1:]],j]=C[i,h]
        out[l]=M
    return out

@cache
def arrange(d,types,p):
    order=list(range(len(p)));M=None
    for target,x in enumerate(p):
        for k in range(order.index(x)-1,target-1,-1):
            L=pair_swap(d,types,k)
            M=L if M is None else {l:L[l]@M[l] for l in L}
            order[k],order[k+1]=order[k+1],order[k]
            types=types[:k]+(types[k+1],types[k])+types[k+2:]
    if M is None:return {l:np.eye(len(g)) for l,g in grouped(d,types).items()}
    return M
def ivs(V):
    # invariant under swapping identical ket letters
    d=len(V[0])
    Z=np.vstack([A-np.eye(d) for A in V])
    if la.norm(Z)<1.e-10:return np.eye(d)
    T=la.null_space(Z,rcond=1.e-9)
    # sparse orthonormal choice via pivoted QR of projection
    U=la.qr(T@T.T,pivoting=True)[0][:,:T.shape[1]]
    U[abs(U)<1.e-10]=0.
    return U
@cache
def symspace(n,colors,d=3):
    r=len(colors);types=tuple(n*x//abs(x) for x in colors)
    qtypes=iz(types)
    PH=grouped(d,types);PQ=grouped(2,qtypes)
    gens=[]
    for c in sorted(set(colors)):
        G=[i for i,x in enumerate(colors) if x==c]
        for a,b in zip(G,G[1:]):
            p=list(range(r));p[a],p[b]=p[b],p[a]
            gens.append((arrange(d,types,tuple(p)),arrange(2,qtypes,tuple(p))))
    out={}
    for l,H in PH.items():
        for q,Q in PQ.items():
            p=len(H)*len(Q)
            if gens:M=ivs([np.kron(A[l],B[q]) for A,B in gens])
            else:M=np.eye(p)
            if M.shape[1]:out[l,q]=M
    return out

def tri(n):return n*(n+1)//2

def report(n,colors):
    t=perf_counter()
    for col in colors:
        J=symspace(n,col)
        D=[A.shape[1] for A in J.values()]
        print(n,col,'blocks',len(D),'rows',sum(tri(p) for p in D),'max',max(D),'total',sum(D),'elapsed',perf_counter()-t,flush=True)
def c31():return ((1,1,1,2),(-1,1,1,2),(1,1,1,-2),(1,1,-1,-2))
def c22():return ((1,1,2,2),(1,1,2,-2),(1,1,-2,-2),(1,-1,2,-2))

if __name__=='__main__':
    import sys
    n=int(sys.argv[1])
    report(n,c31()+c22())

@cache
def offsets(d,types):
    P=grouped(d,types)
    S={};a=0
    for l,g in P.items():
        S[l]=(a,len(g))
        a+=len(g)**2
    return S,a

def basis_op(n,col,d=3):
    PH,h=offsets(d,tuple(n*x//abs(x) for x in col))
    PQ,q=offsets(2,iz(col))
    I=[];J=[];V=[];r=0;tags=[]
    for (l,m),U in symspace(n,col,d).items():
        a,u=PH[l];b,v=PQ[m]
        z=U.shape[1]
        idx=np.arange(z*z).reshape(z,z)
        R,S=np.tril_indices(z)
        idx[R,S]=idx[S,R]=np.arange(r,r+len(R))
        r+=len(R)
        ii,jj=np.nonzero(U)
        val=U[ii,jj]
        A=ii[:,None]//v;B=ii[:,None]%v
        I.append(((a+A*u+A.T)*q+b+B*v+B.T).ravel())
        J.append(idx[jj[:,None],jj].ravel())
        V.append((val[:,None]*val[None,:]*np.where(jj[:,None]==jj,1.,sqrt(.5))).ravel())
        tags.append((l,m,z))
    A=sp.coo_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(J))),shape=(h*q,r)).tocsc()
    clean(A)
    return A,tags
def clean(A,eps=5.e-13):
    A.data[abs(A.data)<eps]=0.;A.eliminate_zeros();return A
def apply_sep(H,Q,Z):
    n,m=H.shape;k,l=Q.shape
    assert Z.shape[0]==m*l
    def tleft(M,Z,h):
        X=Z.tocoo()
        j=X.row//h;t=X.row%h
        s=Z.shape[1]
        B=sp.csr_matrix((X.data,(j,t*s+X.col)),shape=(M.shape[1],h*s))
        Y=(M@B).tocoo()
        R=sp.csr_matrix((Y.data,(Y.row+(Y.col//s)*M.shape[0],Y.col%s)),shape=(M.shape[0]*h,s))
        return clean(R)
    return tleft(Q,tleft(H,Z,l),n)
def perm_matrix(d,n,o):
    A=arrange(d,(n,)*len(o),tuple(o))
    D=sp.block_diag([sp.kron(sp.csr_matrix(U),sp.csr_matrix(U),format='csr') for U in A.values()],format='csr')
    return clean(D)
def act(d,n,r,pt):
    o=[i for i in range(r) if i not in pt]+list(pt)
    U=perm_matrix(d,n,o)
    G,_=channels(d,n,r,tuple(range(r-len(pt),r)))
    return clean(G@U),o
def raw_cone(n,col,B,d=3):
    pt=[i for i,t in enumerate(col) if t<0]
    H,o=act(d,n,len(col),pt)
    Q,_=act(2,1,len(col),pt)
    Z=apply_sep(H,Q,B)
    W,tags=basis_op(n,tuple(col[i] for i in o),d)
    M=clean(W.T@Z)
    return M.tocsr(),tags
def check_iso(M):
    t=perf_counter()
    print('lift',M.shape,'nnz',M.nnz,'isometry test',flush=True)
    rng=np.random.default_rng(465)
    a=rng.normal(size=(M.shape[1],4))
    err=la.norm(M.T@(M@a)-a)/la.norm(a)
    print('error',err,'secs',perf_counter()-t,flush=True)
    assert err<5.e-11
def folder(n,col,d=3):
    return Path('work','bcone_%d_%d_%s'%(d,n,''.join(str(c) if c>0 else 'm'+str(-c) for c in col)))
def store_cones(n,colors,d=3,redo=False):
    t=perf_counter()
    B,_=basis_op(n,colors[0],d)
    check_iso(B)
    for col in colors:
        name=folder(n,col,d)
        if not redo and name.with_suffix('.npz').exists():continue
        print('start',col,perf_counter()-t,flush=True)
        M,tags=raw_cone(n,col,B,d)
        check_iso(M)
        sp.save_npz(name.with_suffix('.npz'),M,compressed=False)
        import json
        name.with_suffix('.json').write_text(json.dumps(tags))
        print('stored',col,perf_counter()-t,flush=True)
def load_cone(n,col,d=3):
    import json
    name=folder(n,col,d)
    M=sp.load_npz(name.with_suffix('.npz'))
    tags=[(tuple(l),tuple(q),v) for l,q,v in json.loads(name.with_suffix('.json').read_text())]
    return M,tags

