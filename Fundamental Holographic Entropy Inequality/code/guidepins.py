from full8 import *
lib=ct.CDLL(str(Path("tmp/guidepins.dll").resolve()))
def words(U,L):
    x=np.zeros((len(U),16),np.uint8)
    p=0
    for col,(_,b) in zip(U.T,L):
        col=col.astype(np.int32)
        for j in range(b):
            t=p+j;x[:,t//8]|=(col>j).astype(np.uint8)<<(t%8)
        p+=b
    return x.view(np.uint64)
def extra(a):
    X=np.zeros(len(a.keys),np.uint64)
    p=0
    for j,(_,b) in enumerate(central.L):
        X|=((a.keys>>j)&1).astype(np.uint64)*(((1<<b)-1)<<p)
        p+=b
    assert p==38
    with np.load("tmp/forced8.npz") as z:
        A=words(z['X'],central.L)[:,0].copy()
        B=words(2*z['Y'],[(y,2*b) for y,b in central.R])
        idx=np.searchsorted(X,A)
        assert np.array_equal(X[idx],A)
    return X,A,B,idx
def labels(a,B):
    D=np.array([355624524233451653,87861133937622671],np.uint64)
    codes=a.P@D;order=codes.argsort()
    z=order[codes[order].searchsorted(B@D)]
    assert np.array_equal(B,a.P[z])
    return z
def lite():
    class Lite:pass
    a=Lite()
    _,a.L,a.R=terms(central.Q,2)
    a.keys=masks(a.L,[b for S,b in a.L])
    a.N=len(a.keys)
    a.P=np.load("tmp/short_V7p_corner_12_48_11.npz")['P']
    return a
def audit(prior='chain2'):
    a=lite();Z=np.load('tmp/'+prior+'.npy')
    assert len(Z)==a.N and Z.min()>=0
    X,A,B,idx=extra(a)
    print('direct mismatches',np.count_nonzero(labels(a,B)!=Z[idx]),flush=True)
    first=np.empty(a.N,np.int32);tight=np.empty_like(first)
    r=lib.rejects(a.N,len(A),ptr(X),ptr(Z),ptr(a.P),ptr(A),ptr(B),ptr(first),ptr(tight))
    assert r>=0
    print('fail',r,'tight counts',np.percentile(tight,[0,25,50,75,95,100]),'first',np.flatnonzero(first>=0)[:50],flush=True)
    np.savez('tmp/'+prior+'forced.npz',first=first,tight=tight)
if __name__=='__main__':audit(*sys.argv[1:])
