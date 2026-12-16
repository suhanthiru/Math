"""Read Hip tables and generate extra scale-two maps. Final files checked
by a separate integer box verifier, regardless of how they were produced."""
from hipgrid import *
from fractions import Fraction
from seeds import folded,loss
from move import mv
from hipsum import mmi

def source(tag,full=False):
    v,k,n,L,R,step,G=spec(tag)
    X,E=box([(m,1) for m,b in L],[1]*len(L),list(range(len(L))) if full else G)
    E[:,2]*=np.array(step,dtype=np.int32)[np.log2(((X[E[:,0]]^X[E[:,1]])@(1<<np.arange(len(L))))).astype(int)]
    name=tag.split('_')[0]
    if name in ('E0','E1','E3','E4'):src='2'+name+'_cube_integer.tsv'
    else:src=name+'_cube_rational.tsv'
    with open('sources/hip/certificates/maps/'+src) as f:
        def labels(A):return [''.join('ABCDEFGH'[i] for i in range(n) if m>>i&1) for m,b in A]
        header=[next(f).split() for _ in range(7)]
        assert header[4][2:]==labels(L) and header[5][2:]==labels(R)
        d=int(header[2][-1])
        if d==2:
            Z=np.array([[int(s) for s in line.split()[1:]] for line in f],np.int16)
        else:
            Z=np.array([[float(Fraction(s))*2 for s in line.split()[1:]] for line in f])
    Rix=X@(1<<np.arange(len(L)))
    assert len(Z)==1<<len(L)
    Y=Z[Rix]
    for x,y in zip(pins(n,L),pins(n,R)):
        r=sum(1<<i for i,b in enumerate(x) if b)
        j=np.searchsorted(Rix,r)
        assert (Y[j]==np.array(y)).all()
    assert loss(E,Y).max()<=1e-4
    return v,L,R,X,E,Y

def easy(tag):
    v,L,R,X,E,Y=source('E3' if tag=='E2' else tag,full=(tag=='E2'))
    if tag=='E2':
        v2,k,n,L2,R2,step,G=spec(tag)
        assert [m for m,b in L]==[m for m,b in L2]
        assert step==G and all(a==b for a,b in zip(step, [w for m,w in L2]))
        out={m:y.copy() for (m,b),y in zip(R,Y.T)}
        vec=np.array(v)*2
        for name in [('A','C','DF'),('A','E','BF'),('A','G','BD')]:
            q,a,b,f=mmi(*name)
            vec+=2*np.array(q)
            for j in range(2):
                inputs={}
                for t,_ in a:
                    if t in out:
                        inputs[t]=(out[t]>0).astype(np.int16)
                        out[t]-=inputs[t]
                    else:inputs[t]=X[:,next(i for i,(m,b) in enumerate(L) if m==t)].astype(np.int16)
                for t,y in f(inputs).items():out[t]=out.get(t,0)+y
        assert (vec==2*np.array(v2)).all()
        # E2 has three weight classes. Start from the full E3 table,
        # then restrict to its own box (the E3 box for this read is full).
        X2,_=box([(m,1) for m,b in L2],[1]*len(L2),G)
        keys=1<<np.arange(len(L))
        ix=np.searchsorted(X@keys,X2@keys)
        assert (X[ix]==X2).all()
        Y=np.stack([out[m] for m,b in R2],axis=1)[ix]
    save(tag,Y)

def search(tag,attempts=16,seconds=280):
    v,L,R,X,E,Y=source(tag)
    n=len(v).bit_length()
    Z=folded(Y,R)
    start=time.monotonic();N=len(X)
    best=int(1e9)
    K=np.zeros(N,np.int32)
    E1=[E];A=X.astype(np.int16)*np.array([b for m,b in L],np.int16)
    for x,y in zip(pins(n,L),pins(n,R)):
        d=np.abs(A-x).sum(1)
        j=int(d.argmin());K[j]=1
        assert d[j]==0
        E1.append(np.column_stack([np.arange(N),np.full(N,j),d]).astype(np.int32))
    E1=np.vstack(E1)
    b=np.array([a for m,a in R],np.int16)
    assert (b%2==0).all()
    J=np.empty(10,np.int32)
    rng=np.random.default_rng(614)
    cache=Path('tmp/count_'+tag+'.npy')
    if cache.exists():
        W=np.load(cache).astype(np.int16)
        best=int(np.maximum(loss(E,W),0).sum())//2
    for h in range(attempts):
        t=time.monotonic()-start
        if t>seconds or best==0:break
        if h==0 and best==int(1e9) or h in (4,10):
            F=Z if h!=4 else Y
            V=np.rint(F+rng.normal(size=F.shape)*1e-8).astype(np.int16)
            bad=np.flatnonzero(V.sum(1)%2)
            j=np.argmax(np.abs(V[bad]-F[bad])+rng.random((len(bad),len(b)))*1.e-8,axis=1)
            delta=np.where(V[bad,j]==0,1,np.where(V[bad,j]==b[j],-1,
                            np.where(F[bad,j]>V[bad,j],1,-1)))
            V[bad,j]+=delta.astype(np.int16)
        else:V=W.copy()
        F=E1 if h%4 in (0,3) else E
        V=np.ascontiguousarray(V)
        out=np.empty_like(V)
        assert (V>=0).all() and (V<=b).all() and (V.sum(1)%2==0).all()
        r=mv.walk_counts(N,len(F),len(R),ptr(F),ptr(K),ptr(b),ptr(V),ptr(out),
                         1149+h,h%4,3500000,14,ptr(J))
        print(tag,h,r,J[:7].tolist(),'s',round(time.monotonic()-start,1),flush=True)
        if r<0:return
        if r<best:
            best=r;W=out.copy();np.save(cache,W)
    if best==0:save(tag,W)

if __name__=='__main__':
    for tag in sys.argv[1:]:
        try:
            if tag in ('E0','E1','E2','E3','E4'):easy(tag)
            else:search(tag)
        except Exception as e:
            import traceback
            traceback.print_exc()
