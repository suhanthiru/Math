"""Integer-only verification. Uses NumPy and python-flint, no optimization."""
from rungs import Rungs,mat,np,flint,perf_counter
from pathlib import Path
import sys,json,gzip,hashlib
Z=flint.fmpz_mat

def cone_sum(F,D,keys):
    for i,K in F:
        V=D.block(*keys[i])
        K=Z(K)
        dim=K.ncols()
        assert K.nrows()==len(V) and dim>0
        G=mat(V.reshape(len(V)**2,D.N))
        yield K,dim,G

def positive(w,k,d):
    W=Z(d,d)
    for i in range(d):
        for j in range(i+1):
            W[i,j]=W[j,i]=w[k]
            k+=1
    p=W.charpoly()
    # det(xI+W) has every coefficient strictly positive. All roots are real.
    assert all((-1)**(d-i)*p[i]>0 for i in range(d+1))
    return W,k

def check(data,k=4,targets=((1,1),(2,1),(3,1)),fn=None,make=Rungs):
    t=perf_counter()
    assert data['k']==k
    D=make(k)
    E=mat(D.eq);R=mat(D.R)
    assert E.rank()+R.rank()==D.N and (E*R).is_zero()
    keys=list(D.keys())
    print("sites",k,"moments",D.N,"relations",E.rank(),"remaining",R.rank())
    B=data['weights']
    assert [(j,s) for j,s,h,w in B]==list(targets)
    assert all(type(h)==int and h>0 and all(type(c)==int for c in w) for _,_,h,w in B)
    residual=[Z(1,D.N) for _ in B]
    ix=0;count=0;big=0
    compressions=[]
    for K,d,V in cone_sum(data['frames'],D,keys):
        if fn is None:
            I=K.transpose().tolist()
            T=Z([[r*s for r in x for s in y] for i,x in enumerate(I) for y in I[:i+1]])
            compressions.extend((T*V*R).tolist())
        for a,(_,_,h,w) in enumerate(B):
            W,nxt=positive(w,ix,d)
            L=K*W*K.transpose()
            residual[a]+=Z(1,L.nrows()**2,L.entries())*V
        ix=nxt
        count+=1
        big=max(big,d)
    print("positive blocks per inequality",count,"free entries",ix,"largest size",big)
    for X,(j,s,h,w) in zip(residual,B):
        assert ix==len(w)
        T=D.target(j,s) if fn is None else fn(D,j,s)
        Y=(X-h*mat(T[None,:]))*R
        print("level",j,"weight",s,"denominator bits",h.bit_length(),"nonzero residuals",sum(u!=0 for u in Y.entries()))
        assert Y.is_zero()
    if fn is None:
        from rungs import F
        C=Z(compressions)
        r=C.rank()
        print('rank of equality constraints',r,'dimension left',R.rank()-r)
        assert R.rank()-r==2
        a=D.normal-D.read(2,[F]*k,F)
        b=D.normal-2*D.read(3,[F]+[0]*(k-1),0)+D.read(3,[F,F]+[0]*(k-2),0)
        extra=[a,b,D.target(k,1)]
        assert Z(compressions+(mat(np.stack(extra))*R).tolist()).rank()==r
        print("equality forces |Tr C|^2=1, vanishing averaged two-site antisymmetry and endpoint sharp equality")
    print("verified in %.3f seconds"%(perf_counter()-t))

if __name__=='__main__':
    assert __debug__
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("graded4.json.gz")
    b=path.read_bytes()
    print("sha256",hashlib.sha256(b).hexdigest())
    check(json.loads(gzip.decompress(b)))
