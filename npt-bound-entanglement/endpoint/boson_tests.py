"""Objective, gauge and explicit two-level spin points in path coordinates."""
from boson_cones import *

@cache
def cg(p,n,j):
    # coupling Sym^p and Sym^n to highest spin p+n-2j
    m=p+n-2*j
    V=np.zeros((p+1,n+1,m+1))
    V[0,j,0]=1.
    for k in range(j):V[k+1,j-k-1,0]=-V[k,j-k,0]*sqrt((j-k)*(n-j+k+1)/((k+1)*(p-k)))
    V[:,:,0]/=la.norm(V[:,:,0])
    J=np.diag([sqrt((k+1)*(p-k)) for k in range(p)],-1)
    K=np.diag([sqrt((k+1)*(n-k)) for k in range(n)],1)
    for k in range(m):
        V[:,:,k+1]=(J@V[:,:,k]+V[:,:,k]@K)/sqrt((k+1)*(m-k))
    return V

@cache
def spinpath(path,n):
    if not path:return np.array([[1.]])
    l=path[-1]
    h=path[-2] if len(path)>1 else (0,0)
    v=spinpath(path[:-1],n)
    B=cg(h[0]-h[1],n,l[1]-h[1])
    return (v@B.reshape(len(B),-1)).reshape(-1,B.shape[2])
@cache
def spinchart(n,col,d=3):
    out=[]
    for (l,q),U in symspace(n,col,d).items():
        if d==3 and l[2]:out.append((U.shape[1],None,None,None));continue
        L=grouped(d,(n,)*len(col))[l];Q=grouped(2,(1,)*len(col))[q]
        H=np.stack([spinpath(p,n) for p in L])
        E=np.stack([spinpath(p,1) for p in Q])
        out.append((U.shape[1],H,E,U.T/sqrt(sqrt(dim(l)*dim(q)))))
    return out

def pack(X):
    i,j=np.tril_indices(len(X))
    return X[i,j]*np.where(i==j,1.,sqrt(2))
def unpack(y,n):
    i,j=np.tril_indices(n)
    X=np.zeros((n,n))
    X[i,j]=X[j,i]=y*np.where(i==j,1.,sqrt(.5))
    return X
def split(y,tags):
    a=0
    for l,q,v in tags:
        yield (l,q),unpack(y[a:a+tri(v)],v)
        a+=tri(v)
    assert a==len(y)
def moment(A,B,col,d=3):
    V=np.ones((1,1))
    for c in col:V=np.kron(V,A if c==1 else B)
    z=[]
    for p,H,E,J in spinchart(len(A)-1,col,d):
        if H is None:z.append(np.zeros(tri(p)));continue
        C=np.einsum('xi,pxu,qiv->pquv',V,H,E,optimize=True).reshape(J.shape[1],-1)
        D=J@C
        z.append(pack((D@D.conj().T).real))
    return np.concatenate(z)

def trace_map(d,n,r):
    PV,h=offsets(d,(n,)*(r-1))
    VH,g=offsets(d,(n,)*r)
    V=grouped(d,(n,)*(r-1))
    W=grouped(d,(n,)*r)
    d0=comb(n+d-1,n)
    A=sp.lil_matrix((h,g))
    for l,L in W.items():
        a,u=VH[l]
        for i,p in enumerate(L):
            k=p[-2];b,v=PV[k]
            xi=V[k].index(p[:-1])
            for j,q in enumerate(L):
                if q[-2]!=k:continue
                xj=V[k].index(q[:-1])
                A[b+xi*v+xj,a+i*u+j]=sqrt(dim(l)/(dim(k)*d0))
    A=A.tocsr()
    assert la.norm((A@A.T).toarray()-np.eye(h))<1.e-10
    return A

def iso_rows(n,col,d=3):
    r=len(col)
    i=col.index(1)
    p=tuple([j for j in range(r) if j!=i]+[i])
    H=trace_map(d,n,r)@perm_matrix(d,n,p)
    Q=trace_map(2,1,r)
    L=(sp.eye(Q.shape[1])-Q.T@Q)@perm_matrix(2,1,p)
    A,_=basis_op(n,col,d)
    Z=sp.kron(H,L,format='csr')@A
    return clean(Z)
def spectrum(n,t=.5):
    T=[]
    for j in range(n+1):
        weights=[sum((-1)**k*comb(j,k)*comb(m,k)*comb(n-m,j-k)/
                (comb(n,k)*comb(n,j-k)) for k in range(j+1)) for m in range(n+1)]
        T.append(sum((-t)**m*comb(n,m)*x for m,x in enumerate(weights)))
    return np.array(T)
def lift(n,col,coeff,square=True,d=3,pts=None):
    if pts is None:pts=(col.index(1),col.index(2))
    p=pts+tuple(j for j in range(len(col)) if j not in pts)
    A=arrange(d,(n,)*len(col),p)
    B=arrange(2,(1,)*len(col),p)
    L=grouped(d,(n,)*len(col))
    Q=grouped(2,(1,)*len(col))
    V=[]
    for (l,q),U in symspace(n,col,d).items():
        e=np.array([coeff[u[1][1],v[1][1]] for u in L[l] for v in Q[q]])
        K=np.kron(A[l],B[q])@U
        V.append(pack((K.T*e)@K*sqrt(dim(l)*dim(q))))
    return np.concatenate(V)
def objective(n,col,t=.5,d=3):
    return lift(n,col,np.outer(spectrum(n,t),[1.,-1.]),d=d)
def trace(n,col,d=3):
    return lift(n,col,np.ones((n+1,2)),d=d)
def randompoint(n,rng,zero):
    def v():
        X=rng.normal(size=(n+1,2))+1j*rng.normal(size=(n+1,2))
        return X/la.norm(X)
    A=la.qr(v(),mode='economic')[0]/sqrt(2)
    B=A[::-1,::-1].conj()*np.outer((-1.)**np.arange(n+1),[1.,-1.]) if zero else v()
    return A,B

def direct(A,B,t=.5):
    n=len(A)-1
    C=A@B.conj().T
    vd=np.vdot(C,C).real
    for k in range(n,0,-1):
        z=np.arange(k)
        C=(C[:-1,:-1]*np.sqrt(np.outer(k-z,k-z))+C[1:,1:]*np.sqrt(np.outer(z+1,z+1)))/k
        vd+=(-t)**(n-k+1)*comb(n,n-k+1)*np.vdot(C,C).real
    return vd

def test(n,colors,d=3):
    rng=np.random.default_rng(37671)
    c=colors[0]
    A=iso_rows(n,c,d)
    p=objective(n,c,d=d)
    h=trace(n,c,d=d)
    pts=[randompoint(n,rng,j>=3) for j in range(8)]
    X=np.stack([moment(u,v,c,d) for u,v in pts],axis=1)
    err=la.norm(X.T@p-np.array([direct(u,v) for u,v in pts]))
    print('n',n,'spectrum',spectrum(n),'trace',la.norm(X.T@h-1),'objective',err,'iso',la.norm(A@X),flush=True)
    assert err<1.e-10 and la.norm(X.T@h-1)<1.e-10 and la.norm(A@X)<1.e-10
    for col in colors:
        R,tag=load_cone(n,col,d)
        V=R@X
        least=min(la.eigvalsh(G)[0] for j in range(len(pts)) for k,G in split(V[:,j],tag))
        print('color',col,'least',least,'shape',R.shape,flush=True)
        assert least>-2.e-12
if __name__=='__main__':
    import sys
    for j in sys.argv[1:]:test(int(j),c31())
