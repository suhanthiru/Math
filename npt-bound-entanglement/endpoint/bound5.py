"""Deterministic residual bounds in the ordinary charts. See replay-five.md.
Dot products are standard real binary64. Positive error bookkeeping uses
conservative prefactors. The input archive describes arbitrary real tests.
"""
from extra5 import *

u=2.**-53
def fro(X):
    a=X.data if sp.issparse(X) else X
    assert a.dtype==np.float64 and a.size<2**30
    # A matrix norm bound with a negligible absolute guard for tiny entries.
    f=sqrt(float(np.sum(np.square(a))))
    assert np.isfinite(f) and f<1.e12
    return 1.0001*f+1.e-80
def beta(X):
    assert sp.isspmatrix_csr(X)
    a=opbound(X)
    assert np.isfinite(a) and a<1.e9
    return 1.0001*a+1.e-80

class Ball(NamedTuple):
    a: object
    e: float
    def scale(self,w):
        # Relative error up to 4u allowed in w.
        return Ball(self.a*w,1.001*abs(w)*(self.e+7*u*fro(self.a))+1.e-70)
    def __add__(self,b):
        if isinstance(b,int) and b==0:return self
        assert self.a.shape==b.a.shape
        c=self.a+b.a
        return Ball(c,1.00001*(self.e+b.e+2*u*fro(c))+1.e-70)
    __radd__=__add__
    def __neg__(self):return Ball(-self.a,self.e)
    def __sub__(self,b):return self+(-b)
    def sym(self):
        return Ball(sym(self.a),1.001*(self.e+3*u*fro(self.a))+1.e-70)

class Frame(NamedTuple):
    a: object
    e: float
    n: float
    def op(self,L,r,k=None,kind='S'):
        A=move(self.a,L,r,k,kind)
        g=1.5**4 if kind in ('W','FW') else 1.
        return Frame(A,1.001*g*(self.e+140*u*fro(self.a))+1.e-70,self.n*g)

def frame_check(T,L,r):
    v=width(T.T.tocsr())
    X=T.T@T-sp.eye(T.shape[1],format='csr')
    gram=fro(X)+3*(v+2)*u*fro(T)**2
    J=Frame(T,0.,1.001)
    d=0.
    for k in range(r-2):
        A=J.op(L,r,k)
        d=max(d,1.001*(fro(T-A.a)+A.e))
    delta=1.001*comb(r-1,2)*d
    # P_sym T and T differ by <=delta. P_sym an orthogonal projection.
    assert gram+delta**2<1.e-7
    return Frame(T,delta,1.001),gram
def goodframes(folder,r):
    F=symframes(folder,r)
    S={};d=0.;g=0.;dims=0
    for L,T in F.items():
        v,z=frame_check(T,L,r)
        S[L]=v;g=max(g,z);d=max(d,v.e);dims+=orbit_size(L)*dd(L)*T.shape[1]
    assert dims==comb(162+r-2,r-1)*162
    print('frames',r,len(F),'total dim',dims,'T error',d,'gram error',g,flush=True)
    return S

def simple_comp(T,W):
    # T^t W.
    U=T.a.T.tocsr()
    cost=2*(width(U)+2)*u*beta(U)*fro(W.a)
    err=cost+T.e*W.n+W.e*(T.n+T.e)
    return Ball((U@W.a).toarray(),1.001*err+1.e-70).sym()
def nesterr(A,B,h):
    # Error of A^t M B, h=Frobenius norm bound of computed M.
    # Includes error in A,B and products, omits the error in M.
    x=2*(width(A.a.T.tocsr())+2)*u*beta(A.a)
    y=2*(width(B.a.T.tocsr())+2)*u*beta(B.a)
    return 1.001*((x+A.e)*B.n+(A.n+A.e+x)*(y+B.e))*h+1.e-70
def raw_comp(A,H,B):
    X=A.a.T.tocsr();Y=B.a.T.tocsr()
    Z=X@(Y@H.a.T).T
    e=nesterr(A,B,fro(H.a))+A.n*B.n*H.e
    return Ball(Z,1.001*e).sym()
def safe_extra(folder):
    z=np.load(folder/'extra.npz',allow_pickle=False)
    E=make_extra(folder)
    for a in ('g','h','j','k','F4','F5'):
        raw=defaultdict(float)
        for i,t in enumerate(z[a+'labels']):
            L=parse(t)
            n=fro(z[a+'%d'%i])
            if a[0]=='F':raw[L[:-1]]+=n
            else:raw[L]=n
        if a[0]=='F':
            J='J'+a[1]
            E[J]={L:Ball(H,400*u*raw[L[:-1]]+1.e-70) for L,H in E[J].items()}
        else:
            E[a]={L:Ball(H,40*u*raw[L]+1.e-70) for L,H in E[a].items()}
    return E

def nested(L,r,A,F,B,gauge=False):
    # Blocks are direct sums over ordinary parents, including copies.
    ix=branch_ix(L,r,gauge)
    U=A.a;V=B.a
    Z=np.zeros((U.shape[1],V.shape[1]))
    h=0.;g=0.;n=0
    for P,ids in ix:
        if P not in F:continue
        X=U[ids,:].T.tocsr()
        Y=V[ids,:].T.tocsr()
        H=F[P];g=max(g,H.e)
        if X.nnz and Y.nnz:
            Z+=X@(Y@H.a.T).T
            h+=fro(H.a)**2
            n+=1
    # Products in a zero computed row contribute no rounding. For the
    # frame perturbation the norm of every block must still be included.
    h=1.0001*sqrt(sum(fro(F[P].a)**2 for P,ids in ix if P in F))
    assert n<=1000
    e=nesterr(A,B,h)+A.n*B.n*g
    # Sum of Frobenius norms of absolute summands is <= sqrt(n)
    # times the product of the two operator norms and h, up to rounding.
    e+=3*u*(n+1)*sqrt(n+1)*A.n*B.n*h
    return Ball(Z,1.001*e+1.e-70).sym().scale(1./(9. if gauge else sqrt(162.)))
def bounded_tests(L,r,T,E):
    S=T.op(L,r)
    W=T.op(L,r,kind='W')
    H=T.op(L,r,kind='FW')
    Q=T.op(L,r,kind='Q')
    a,b=('j','k') if r==4 else ('g','h')
    return dict(M=simple_comp(T,W),
                gauge=nested(L,r,S,E['J'+str(r)],S,True),
                a=nested(L,r,S,E[a],H),
                b=nested(L,r,T,E[b],W),
                q=nested(L,r,T,E[b],Q),
                c=nested(L,r,S,E['j' if r==4 else 'lower'],S))
def upper(X):
    # Candidate c needs no accuracy guarantee. Verify by a Gram residual.
    Y=X.a
    assert np.array_equal(Y,Y.T) and len(Y)<400
    n=len(Y)
    t=la.eigvalsh(Y)[-1]
    c=float(t)+1.e-11
    M=c*np.eye(n)-Y
    R=la.cholesky(M,lower=True,check_finite=True)
    H=R@R.T
    d=fro(M-H)+4*u*(fro(M)+fro(H))+2*(n+2)*u*fro(R)**2
    a=1.0001*(X.e+d)+3*u*abs(c)+1.e-60
    assert np.isfinite(c) and np.isfinite(a) and a>=0
    return c+a,c,X.e,d
def report(name,items):
    x=[(upper(v),L) for L,v in items.items()]
    t=max(x)
    print('test',name,len(x),'upper',t[0][0],'worst',t,'max components',np.max([a for a,l in x],axis=0).tolist(),flush=True)
    return t[0][0]
