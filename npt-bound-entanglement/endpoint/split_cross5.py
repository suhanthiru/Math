"""Compensated local partial transposes. See the companion error analysis."""
from split_dot5 import *

@cache
def cross_pair(d,r,c):
    M=model(d,r,c)
    A=model(d,r)
    U=crossing(d,r,c)
    R=A.M*M.M.transpose()*(M.M*M.M.transpose()).inv()
    H=np.rint(U*2**22)*2.**-22
    D=np.zeros_like(U)
    for i,j in product(range(M.n),repeat=2):
        v=frac(R[i,j])
        z=v*abs(v)*A.sc[i]/M.sc[j]
        if not z:
            assert H[i,j]==0 and U[i,j]==0
            continue
        n=isqrt((abs(z.numerator)<<192)//z.denominator)
        k=n if z>0 else -n
        t=k-(int(H[i,j]*2**22)<<74)
        assert abs(t)<=1<<74
        D[i,j]=t/float(1<<96)
        assert abs(D[i,j])<=2.**-22
    return U,H,D

def advance(H,L,T,E):
    # H,L are a pair for the input matrix, T,E for the left factor.
    assert H.size<3200000 and H.shape[-2]<=42
    X=H if L is None else H+L
    if L is None:A,B=grid(X,25)
    else:
        A=grid(X,25)[0]
        B=(H-A)+L
    return T@A,(T@B)+(E@X)

def tight_transpose(A,B,r,c,batch=960000):
    # Grouping agrees with tr4 in poly_cross5. Store the high and low
    # products separately until the final selection of unique entries.
    T,U,V=cross_pair(3,r,c)
    R,W,Z=cross_pair(2,r,c)
    n=len(T);m=len(R)
    assert A.shape==B.shape==(comb(n+3,4),m) and A is not B
    C=comps(T)
    assert max(s[0] for s in C)<=13 and m<=42
    count=0;work=0
    rows={};cols={};upper={};lower={}
    for d in {s[0] for s in C}:
        for D,j in [(rows,1),(cols,2)]:
            D[d]=np.array([s[j] if s[0]==d else np.zeros(d) for s in C],dtype=np.int32)
        for D,M in [(upper,U),(lower,V)]:
            D[d]=np.array([M[np.ix_(s[1],s[2])] if s[0]==d else np.zeros((d,d)) for s in C])
    for dim,group in groups(C):
        h=max(1,batch//(m*prod(dim)))
        pos=[np.arange(d,dtype=np.int32).reshape(tuple(d if i==j else 1 for j in range(4))) for i,d in enumerate(dim)]
        asc=[pos[i]<=pos[i+1] for i in range(3)]
        for o in range(0,len(group),h):
            G=group[o:o+h]
            a=len(G)
            def inds(X):
                return rank4(*(X[d][G[:,i],:].reshape((a,)+pos[i].shape) for i,d in enumerate(dim)),n)
            X=A[inds(cols)].reshape(a,-1,m)
            Y=None
            work+=X.size
            for j,d in enumerate(dim):
                X=X.reshape(a,d,-1)
                if Y is not None:Y=Y.reshape(a,d,-1)
                X,Y=advance(X,Y,upper[d][G[:,j]],lower[d][G[:,j]])
                X=X.reshape(a,d,-1,m).transpose(0,2,1,3)
                Y=Y.reshape(a,d,-1,m).transpose(0,2,1,3)
            X,Y=advance(X.reshape(-1,m).T,Y.reshape(-1,m).T,W,Z)
            H=(X+Y).T.reshape(a,*dim,m)
            ix=inds(rows)
            if any(dim[i]==dim[i+1] and dim[i]>1 for i in range(3)):
                ok=np.ones(ix.shape,dtype=bool)
                for j in range(3):
                    if dim[j]!=dim[j+1] or dim[j]==1:continue
                    v=G[:,j]==G[:,j+1]
                    if np.any(v):ok[v]&=asc[j]
                B[ix[ok]]=H[ok]
                count+=int(ok.sum())
            else:
                B[ix]=H
                count+=ix.size
            del X,Y,H
    assert count==len(A)
    for start in range(0,len(B),200000):assert np.all(np.isfinite(B[start:start+200000]))
    return work

def sharp_field(folder,r,i):
    c=(0,1,1,2,2)[i]
    A=np.empty(shape(r))
    n,e,loc=tight_gram(folder/('v%d.npz'%i),r,c,A)
    B=np.full_like(A,np.nan)
    start=perf_counter()
    steps=tight_transpose(A,B,r,c)
    del A
    print('split crossed',i,'HS err',e,'+',2.*u*n,'expanded',steps,'sec',round(perf_counter()-start,3),flush=True)
    return B,e+2*u*n+1.e-55

def check():
    rng=np.random.default_rng(19820)
    for r in (2,3,4,5):
        for c in range(1,r//2+1):
            T,U,V=cross_pair(3,r,c)
            R,W,Z=cross_pair(2,r,c)
            print('r,c',r,c,'local agreement',np.max(abs(T-(U+V))),np.max(abs(R-(W+Z))))
            assert np.max(abs(T-(U+V)))<=2*u and np.max(abs(R-(W+Z)))<=2*u
            if r==5:continue
            A=rng.normal(size=shape(r))
            B=np.full_like(A,np.nan)
            Y=np.full_like(A,np.nan)
            k=tight_transpose(A,B,r,c,batch=20000)
            assert k==tr4(A,Y,T,R)
            n=len(T)
            I=rank4(*(np.indices((n,)*4,dtype=np.int32).reshape(4,-1)),n)
            D=direct(A,T,R)
            print('work',k,'direct',np.max(abs(B[I]-D)),'unsplit',np.max(abs(B-Y)))
            assert max(np.max(abs(B[I]-D)),np.max(abs(B-Y)))<1.e-13
if __name__=='__main__':check()
