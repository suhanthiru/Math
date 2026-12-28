"""Smaller error bounds for compressed and nested products and symmetric frames."""
from split_cross5 import *

@cache
def local_axis(x,r,k,kind):
    G=model(len(x),r);H=G.S[swap(r,k)][x]
    w=G.w[x]
    A=np.empty((len(w),len(w)))
    B=np.empty_like(A)
    for i,j in product(range(len(w)),repeat=2):
        h=frac(H[i,j])
        m=h*h*w[i]/w[j]
        v=isqrt((m.numerator<<192)//m.denominator)
        if h<0:v=-v
        if len(x)==3 and kind=='W':v=(int(i==j)<<96)-(v//2)
        if len(x)==3 and kind=='FW':v=v-(int(i==j)<<95)
        j0=(v+(1<<73))>>74
        assert abs(j0)<=1<<23
        A[i,j]=j0*2.**-22
        B[i,j]=(v-(j0<<74))/float(1<<96)
    assert max((abs(A)+abs(B)>0).sum(0))<=2 and max((abs(A)+abs(B)>0).sum(1))<=2
    assert abs(B).max()<=2.**-22
    return A,B

@cache
def richaxis(m,n,x,r,k,kind):
    def kron(Z):
        return sp.kron(sp.eye(m,format='csr'),sp.kron(csr_matrix(Z),sp.eye(n,format='csr'),format='csr'),format='csr')
    return tuple(kron(a) for a in local_axis(x,r,k,kind))

def pairs(T,L,r,k=None,kind='S'):
    if k is None:k=r-2
    D=raw_dim(L,r)
    assert prod(T.shape)<1<<24 and T.has_canonical_format
    X=T;Y=None
    for i,x in enumerate(L):
        if (kind=='Q' and len(x)==3) or (kind=='FW' and len(x)==2):continue
        A,B=richaxis(prod(D[:i]),prod(D[i+1:]),x,r,k,kind)
        if Y is None:M=X
        else:M=X+Y
        C,V=sparsegrid(M,29)
        if Y is not None:V=(X-C)+Y
        X,Y=A@C,(A@V)+(B@M)
    return X,Y

class PreciseFrame(NamedTuple):
    a: object
    e: float
    n: float
    def op(self,L,r,k=None,kind='S'):
        X,Y=pairs(self.a,L,r,k,kind)
        Z=X+Y
        Z.sort_indices()
        g=1.5**4 if kind in ('W','FW') else 1.
        e=g*(self.e+.05*u*fro(self.a))+u*fro(Z)
        return PreciseFrame(Z,1.003*e+1.e-65,self.n*g)

def accurate_frames(folder,r):
    F=symframes(folder,r)
    S={};h=0.;g=0.;dims=0
    for L,T in F.items():
        v=width(T.T.tocsr())
        gram=fro(T.T@T-sp.eye(T.shape[1],format='csr'))+3*(v+2)*u*fro(T)**2
        d=0.
        for k in range(r-2):
            X,Y=pairs(T,L,r,k)
            Z=X-T
            d=max(d,fro(Z+Y)+2*u*fro(Z)+.05*u*fro(T))
        delta=1.002*comb(r-1,2)*d+1.e-60
        assert gram+delta**2<1.e-7
        S[L]=PreciseFrame(T,delta,1.001)
        h=max(h,delta);g=max(g,gram)
        dims+=orbit_size(L)*dd(L)*T.shape[1]
    assert dims==comb(162+r-2,r-1)*162
    print('split frames',r,len(F),'total dim',dims,'T error',h,'gram error',g,flush=True)
    return S

def op_upper(H):
    # Spectral norm bounded above by two elementary estimates.
    return min(fro(H),1.001*opbound(H)+1.e-75)

def precise_comp(T,H):
    X=Dot(T.a.T.tocsr())
    Y,a=X(H.a)
    Z,b=X(np.ascontiguousarray(Y.T))
    e=b+(T.n+T.e)*a+(2*T.n+T.e)*T.e*op_upper(H.a)+T.n*T.n*H.e
    return Ball(Z,1.002*e+1.e-60).sym()

def nested2(L,r,A,F,B,gauge=False):
    ix=branch_ix(L,r,gauge)
    U=A.a;V=B.a
    Z=np.zeros((U.shape[1],V.shape[1]))
    g=h=e=0.;n=0;cost=0.
    for P,ids in ix:
        if P not in F:continue
        X=U[ids,:].T.tocsr()
        Y=V[ids,:].T.tocsr()
        H=F[P];g=max(g,H.e)
        h=max(h,op_upper(H.a))
        if X.nnz and Y.nnz:
            # The two local roundoff terms use actual operand widths
            # and Frobenius sizes. No estimate by a full parent sum.
            R=Y@H.a.T
            D=X@R.T
            cy=(width(Y)+1)*u*beta(Y)*fro(H.a)
            cx=(width(X)+1)*u*beta(X)*fro(R)
            Z+=D
            e+=1.003*(cx+(A.n+A.e)*cy+u*fro(Z))+1.e-75
            n+=1
    assert n<=1000
    e+=(A.e*B.n+(A.n+A.e)*B.e)*h+A.n*B.n*g
    return Ball(Z,1.002*e+1.e-65).sym().scale(1./(9. if gauge else sqrt(162.)))

def tests2(L,r,T,E):
    S=T.op(L,r)
    W=T.op(L,r,kind='W')
    H=T.op(L,r,kind='FW')
    Q=T.op(L,r,kind='Q')
    a,b=('j','k') if r==4 else ('g','h')
    return dict(M=simple_comp(T,W),
                gauge=nested2(L,r,S,E['J'+str(r)],S,True),
                a=nested2(L,r,S,E[a],H),
                b=nested2(L,r,T,E[b],W),
                q=nested2(L,r,T,E[b],Q),
                c=nested2(L,r,S,E['j' if r==4 else 'lower'],S))

def equality2(folder,E,fr,compare=False):
    C={};T={};W={}
    err=0.
    for L,U in fr.items():
        v=tests2(L,5,U,E)
        if compare:
            w=bounded_tests(L,5,Frame(U.a,U.e,U.n),E)
            for a in v:
                D=fro(w[a].a-v[a].a)
                err=max(err,D/(w[a].e+v[a].e))
                assert D<w[a].e+v[a].e
        C[L]=v['M']+(v['gauge']-v['a']+v['b']+v['c']).scale(E['b'])
        T[L]=v['q'].scale(-2.*E['b'])
        W[L]=[v['M'].e]+[E['b']*v[a].e for a in ('gauge','a','b','c')]
    L=max(C,key=lambda l:C[l].e)
    print('split top error high',C[L].e,L,'components',W[L],'max',np.max(list(W.values()),axis=0),'agreement',err,flush=True)
    return C,report('b',T)

def check():
    folder=Path('five-certificate')
    f=accurate_frames(folder,5)
    E=safe_extra(folder)
    with_change(Path('five-extra'),E,f)
    x,y=lower(folder,E)
    C,h=equality2(folder,E,f,True)
    U=two_signs(Path('five-extra'),f)
    for L in C:C[L]=C[L]+U[L].scale(E['b'])
    print('before large cuts',x,y,h,'max error',max(X.e for X in C.values()),flush=True)
if __name__=='__main__':check()
