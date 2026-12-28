"""Check a rational four-copy bosonic Werner certificate. No optimizer imports."""
from pathlib import Path
from math import comb
from itertools import permutations
from functools import cache
import hashlib,gzip,json,sys
import exact_paths as e
from exact_paths import np,F,Mat,dim,perf_counter

N=4
D=3
C=((1,1,1,2),(-1,1,1,2),(1,1,1,-2),(1,1,-1,-2))
ORDER=(1,2,3,0)
PAIR=(2,3,0,1)

def spectrum(n):
    vals=[]
    for j in range(n+1):
        z=F(0)
        for s in range(n+1):
            u=sum(F((-1)**h*comb(j,h)*comb(s,h)*comb(n-s,j-h),comb(n,h)*comb(n,j-h))
                  for h in range(j+1))
            z+=u*comb(n,s)*F(-1,2)**s
        vals.append(z)
    return vals

def metric(d,T):
    H=e.norms(d,T)
    return {l:np.array([F(1)/v for v in h],object) for l,h in H.items()}

def target(n=N):
    W=[]
    for d,k,s in [(3,n,spectrum(n)),(2,1,[1,-1])]:
        t=(k,)*4
        h=metric(d,t)
        A=e.arrange(d,t,e.inverse(PAIR))
        R=[]
        for l,G in e.groups(d,t).items():
            w=np.array([s[u[1][1]] for u in G],object)*h[l]
            R.append(((A[l]*w)@A[l].T).ravel())
        W.append(np.concatenate(R))
    return np.outer(*W)

@cache
def extend(d,k):
    # Tensor the identity in the last slot (coefficient coordinates).
    # The second matrix returns the normalized partial trace.
    u=(k,)*3;t=u+(k,)
    G=e.groups(d,u)
    start={l:i.start for l,i,_ in e.offsets(d,u)}
    X=np.zeros((e.coeff(d,t),e.coeff(d,u)),object)
    Y=np.zeros(X.T.shape,object)
    d0=comb(k+d-1,k)
    for l,J,r in e.offsets(d,t):
        H=e.groups(d,t)[l]
        for a,p in enumerate(H):
            h=p[-2];m=len(G[h])
            i=G[h].index(p[:-1])
            w=e.norm(h,k,l)
            for b,q in enumerate(H):
                if q[-2]!=h:continue
                j=G[h].index(q[:-1])
                u0=J.start+a*r+b;v0=start[h]+m*i+j
                X[u0,v0]=F(1)/w
                Y[v0,u0]=w*F(dim(l),d0*dim(h))
    return X,Y

@cache
def tracefree():
    X,Y=extend(2,1)
    return np.eye(X.shape[0],dtype=object)-X@Y

def iso_blocks(Z,n=N,only=None):
    # Z has physical three-slot rows and label four-slot columns.
    # Extend by I on slot 3 physically. Remove the label partial trace,
    # return that slot to position 0, and take the Hermitian part.
    P=e.inverse(ORDER)
    U=e.arrange(3,(n,)*4,P);V=e.arrange(2,(1,)*4,P)
    X=extend(3,n)[0];Y=tracefree()
    H=Z@Y.T
    L={}
    for l,i,r in e.offsets(3,(n,)*4):
        if only is not None and l not in only:continue
        R=X[i]
        a,b=np.nonzero(R)
        for q,j,s in e.offsets(2,(1,)*4):
            A=np.zeros((r*r,s*s),object)
            A[a]=R[a,b,None]*H[b,j]
            if not np.any(A):continue
            B=np.kron(U[l],V[q])
            G=A.reshape(r,r,s,s).transpose(0,2,1,3).reshape(r*s,r*s)
            L[l,q]=B@((G+G.T)*F(1,2))@B.T
    return L

@cache
def symmetrizer(n=N):
    t=(n,)*4;r=(1,)*4
    G=[(e.arrange(3,t,p+(3,)),e.arrange(2,r,p+(3,))) for p in permutations(range(3))]
    return {(l,m):sum(np.kron(A[l],B[m]) for A,B in G)*F(1,6)
            for l in G[0][0] for m in G[0][1]}

def check_psd_int(H,required=False):
    assert H==H.transpose()
    # Fraction-free positivity by ranks and one full-rank principal minor.
    n=H.nrows()
    if n==0:return 0
    A=H.tolist()
    if required:idx=list(range(n))
    else:
        R,r,g=H.rref()
        J=R.tolist()
        idx=[next(j for j in range(n) if J[i][j]) for i in range(g)]
    w=len(idx)
    if w==0:return 0
    G=Mat([[A[i][j] for j in idx] for i in idx])
    B=G.tolist()
    for i in range(1,w+1):
        T=G if i==w else Mat([row[:i] for row in B[:i]])
        assert T.det()>0,('nonpositive principal determinant',i,w)
    return w

def fromdata(terms,col):
    out={}
    for l,q,M,H in terms:
        key=(tuple(l),tuple(q))
        assert key not in out
        A=Mat(M);Y=Mat(H)
        check_psd_int(Y,True)
        Z=A*Y*A.transpose()
        out[key]=np.array(Z.tolist(),object)
    return out

def residual(data,verbose=True):
    t=perf_counter()
    assert len(data['positive'])==3
    scale=int(data['den'])
    assert scale>0
    H=target()*scale
    for cols,L in zip(C[1:],data['positive']):
        G=fromdata(L,cols)
        for lab,W in G.items():
            assert len(W)==len(e.groups(3,e.oriented(cols,N))[lab[0]])*len(e.groups(2,e.oriented(cols,1))[lab[1]])
        X=e.compose(G,N,cols)
        H-=e.pt(X,N,cols,True)
        if verbose:print('positive family',cols,'blocks',len(G),'elapsed',round(perf_counter()-t,2),flush=True)
    Y=iso_blocks(np.array(data['gauge'],object))
    H-=e.compose(Y,N,C[0])
    return H

def verify(data):
    t=perf_counter()
    H=residual(data)
    P=symmetrizer()
    MH=metric(3,(N,)*4);MQ=metric(2,(1,)*4)
    ranks=[];shifted=0
    for key,X in e.view(H,N,C[0]):
        if key[0][2]>0:
            w=np.kron(MH[key[0]],MQ[key[1]])
            X=X-np.diag(w*F(data['den'],20000))
            shifted+=1
        G,_=e.integer(X)
        A,_=e.integer(P[key])
        ranks.append(check_psd_int(A*G*A.transpose()))
    print('residual blocks',len(ranks),'sum of ranks',sum(ranks),'shifted by 1/20000',shifted,
          'denominator bits',int(data['den']).bit_length(),'elapsed',round(perf_counter()-t,2))
    print('Verified four-copy bosonic qutrit endpoint.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable Python assertions')
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('boson4.json.gz')
    print('sha256',hashlib.sha256(p.read_bytes()).hexdigest())
    verify(json.loads(gzip.decompress(p.read_bytes())))
