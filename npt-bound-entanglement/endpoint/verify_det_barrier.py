"""Independent use of the four signed directions. Integer arithmetic only."""
from det_barrier import *
def interior():
    ix,n,_,_=orb()
    e=np.zeros(len(n),np.int64)
    for i,j,s in [(0,0,27**2),(trans(0,1),trans(2,3),-27),(P.index(K4[1]),P.index(K4[1]),1)]:
        # Store the coefficient, constant on the whole orbit.
        e[ix[(24**2+24+1)*i]]=s
        assert ix[(24**2+24+1)*j]==ix[(24**2+24+1)*i]
    return e
def eval_prod(sites,expected=None):
    # The two products A,B in the determinant are kept separate.
    # Use 2I-F, so there are no fractions before the group mean.
    M=perm(3);I=np.eye(81,dtype=np.int64)
    def F(i,j):return M[trans(i,j)]
    def pt(X):return X.reshape((3,)*8).swapaxes(3,7).reshape(81,81)
    A=(2*I-F(0,2))@(2*I-F(1,3))
    B=(2*I-F(0,3))@(2*I-F(1,2))@M[P.index(K4[1])]
    def pieces(X):return np.stack([X,X-F(0,1)@X,X-pt(pt(F(0,3))@pt(X))])
    T=np.stack([pieces(A),pieces(B)])
    a=np.zeros(3,dtype=object)
    for p in K4:
        z=np.ones((2,3),dtype=object)
        for L in sites:
            v=kron([np.array(L[i],np.int64) for i in p])
            assert 81**2*int(abs(v).max())**2*int(abs(T).max())<2**62
            f=(v@T@v).astype(object)
            if expected is not None:assert np.array_equal(f,np.stack([expected,expected]))
            z*=f
        a+=z[0]-z[1]
    assert not (a%4).any()
    return a//4

def product_tests():
    a,b,c=map(tuple,np.eye(3,dtype=int))
    J=(a,b,a,b)
    L=(a,a,b,b)
    U=(a,b,b,b),((1,-2,0),(1,-3,0),a,b)
    V=(a,b,b,(-1,-4,3)),((0,5,-1),(1,-2,-1),a,b)
    for sites in [[*U,J],[(a,b,b,a),J,J],[*V,L],[(a,b,c,c),(c,c,a,b),L]]:
        for i,j in ((0,1),(2,3)):
            assert any(np.dot(t[i],t[j])==0 for t in sites)
        print('product D, alt S, alt H',*eval_prod(sites),flush=True)
    a1,a2,a3,a4=(eval_prod(s) for s in [[*U,J],[(a,b,b,a),J,J],[*V,L],[(a,b,c,c),(c,c,a,b),L]])
    assert a1[1]<0 and a1[2]==0 and a2[1]>0
    assert a3[1]==a4[1]==0 and a3[2]<0<a4[2]
    for letter,w in ((J,(1,1,1)),(L,(4,0,4)),((a,a,a,a),(1,0,0))):
        eval_prod([letter],w)
        print('padding factors for D, alt S and alt H',w)
def matrix(data):
    return Z(data)
def apply_fast(L,Y):
    # H[j1,j2,j3] -> the restricted operator; integer products.
    ix,n,_,_=orb()
    R=Y[ix].reshape(24,24,24)
    shape=[len(a) for a in L]
    for j,H in enumerate(L):
        D=np.moveaxis(R,j,0)
        T=mat(H.reshape(-1,24))*mat(D.reshape(24,-1))
        R=np.moveaxis(arr(T).reshape((-1,)+D.shape[1:]),0,j)
    d=prod(shape)
    Q0=R.reshape([i for d in shape for i in [d,d]]).transpose(0,2,4,1,3,5)
    return mat(Q0.reshape(d,d))

def verify():
    import hashlib
    X=controls()
    A,R=tests()
    S=interior()
    b=Path(__file__).with_name('det_direction.json.gz').read_bytes()
    print('sha256',hashlib.sha256(b).hexdigest())
    Y=np.asarray(json.loads(gzip.decompress(b)),object)
    assert Y.shape==(len(S),4) and all(type(j)==int for j in Y.ravel())
    assert not (A@Y).any() and not (A.astype(object)@S).any()
    assert not (A@X.T).any() and not (R@X.T).any()
    V=mat(R@Y)
    print('effect rank',V.rank(),'matrix',V,flush=True)
    assert V.rank()==4
    L=Z([[1,-3,3,-1,0,0,0],[1,0,0,0,-3,3,-1],[0,0,0,1,0,0,0]])
    assert (L*V).is_zero() and L.rank()==3
    t=perf_counter();n=0;lr=0;ll=0
    for u,h,B in blocks():
        G=apply_fast(B,X.sum(0))
        Z0=apply_fast(B,S.astype(object))
        assert G==G.transpose() and Z0==Z0.transpose()
        N=null(G);J=null(Z0)
        lr+=N.ncols();ll+=J.ncols()
        assert (G*J).is_zero()
        for y in Y.T:
            H=apply_fast(B,y)
            assert H==H.transpose()
            assert (N.transpose()*H*N).is_zero()
            assert (H*J).is_zero()
        n+=1
    print('blocks',n,'nullities',lr,ll,'seconds',perf_counter()-t,flush=True)
    product_tests()
    print('verified')
if __name__=='__main__':
    assert __debug__
    verify()
