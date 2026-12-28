"""Integer verifier for an interval of nonphysical first-zero moments."""
from verify_det_barrier import apply_fast,interior
from det_barrier import *
from math import comb
import hashlib
def rows_at(t):
    M=perm(3);I=np.eye(81,dtype=np.int64)
    def F(i,j):return M[trans(i,j)]
    D=(I-t*F(0,2))@(I-t*F(1,3))
    B=(I-t*F(0,3))@(I-t*F(1,2))@M[P.index(K4[1])]
    def pt(X):return X.reshape((3,)*8).swapaxes(3,7).reshape(81,81)
    def maps(X):
        assert 0<=t<=20
        Y=[X,F(0,1)@X,pt(pt(F(0,3))@pt(X))]
        a,b,c=[(M.reshape(24,-1)@y.ravel()).astype(object) for y in Y]
        return group_sum(np.stack([kron([a]*3)]+[kron([q]*i+[a]*(3-i)) for q in (b,c) for i in range(1,4)]))
    return maps(D)-maps(B)
def conditions(m,low,den):
    assert 0<2*low<den
    for t in range(m+7):
        R=rows_at(t)
        z=den*(1-2*t);h=den-2*low
        c=np.array([comb(m,i)*z**i*(h-z)**(m-i) for i in range(m+1)],object)
        yield R,c
def verify(path):
    b=Path(path).read_bytes()
    print('sha256',hashlib.sha256(b).hexdigest())
    d=json.loads(gzip.decompress(b))
    low,den=d['left']
    X=np.asarray(d['points'],object)
    m=len(X)-1
    assert X.shape==(m+1,len(orb()[1])) and all(type(y)==int for y in X.ravel())
    assert 0<=m<=14
    A,_=tests()
    assert not (A@X.T).any()
    tr=X@group_sum(kron([gram(3)[0]]*3))[0]
    assert min(tr)>0
    print('degree',m,'left',low,den,'coefficient bits',max(t.bit_length() for t in X.ravel()))
    for R,c in conditions(m,low,den):
        assert not (R@(c@X)).any()
    print('trace positive, orthogonality and polynomial checks passed at',m+7,'points',flush=True)
    t=perf_counter();n=0;s=0
    for u,h,L in blocks():
        H=apply_fast(L,interior().astype(object))
        J=null(H)
        for z in X:
            G=apply_fast(L,z)
            assert G==G.transpose()
            p=G.charpoly();r=G.nrows()
            assert all((-1)**(r-i)*p[i]>=0 for i in range(r+1)),(u,h)
            q=next(i for i in range(r+1) if p[i])
            assert q==J.ncols() and (G*J).is_zero()
            s+=q
            n+=1
    print('PSD restrictions',n,'nullity sum',s,'time',perf_counter()-t)
    print("verified")
if __name__=='__main__':
    assert __debug__
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('det_path.json.gz'))
