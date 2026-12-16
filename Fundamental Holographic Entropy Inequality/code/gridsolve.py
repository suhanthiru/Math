"""Generate tables on a compatible box with arbitrary constant step per axis.
A common group id imposes compatibility constraints. A singleton group suffices
for an independent axis. See boxcheck.py for the separate verifier."""
from parity import *
from stars import hipvec
import gzip
libgrid=ct.CDLL(str(Path('tmp/gridsolve.dll' if os.name=='nt' else 'tmp/gridsolve.so').resolve()))

def box(L,steps,groups):
    indices=[[i for i,j in enumerate(groups) if j==g] for g in sorted(set(groups))]
    byclass=[]
    for I in indices:
        S=[(L[i][0],L[i][1]//steps[i]) for i in I]
        M=size(S)
        assert all(L[i][1]%steps[i]==0 for i in I)
        byclass.append((M,S))
    tot=math.prod(m for m,S in byclass)
    print('box',tot,'classes',[m for m,S in byclass],flush=True)
    if tot>3200000:raise ValueError('box too large')
    X=np.empty((tot,len(L)),np.uint8)
    idx=np.arange(tot)
    for I,(m,S) in zip(indices,byclass):
        Y=enumerate_X(S,'unit')
        X[:,I]=Y[idx%m]*np.array([steps[i] for i in I],np.uint8)
        idx//=m
    key=grid_id(X,L)
    if not np.all(key[1:]>key[:-1]):
        order=np.argsort(key)
        X=X[order];key=key[order];del order
    assert np.all(key[1:]>key[:-1])
    E=[];u=1
    for j,(_,a) in enumerate(L):
        hi=np.flatnonzero(X[:,j])
        codes=key[hi]-u*steps[j]
        lo=np.searchsorted(key,codes)
        good=(key[lo]==codes)
        e=np.empty((int(good.sum()),3),np.int32)
        e[:,0]=hi[good];e[:,1]=lo[good];e[:,2]=steps[j]
        E.append(e);u*=a+1
    return X,np.concatenate(E)

def lists(n,L,R,X,steps,parity=True):
    t=time.monotonic()
    Y=output_labels(R,35000)
    N=len(X);m=len(Y);w=(m+63)//64
    dmax=max(steps)
    assert w<=1024 and (N+(dmax+1)*m)*w<322000000
    print('labels',len(Y),'bitsets',w,flush=True)
    P=np.ascontiguousarray(packed(R,Y)[:,:(sum(b for _,b in R)+63)//64])
    M=sets(n,R,Y)
    yp=Y.sum(1)%2
    par=[int.from_bytes(np.packbits(yp==h,bitorder='little').tobytes(),'little') for h in range(2)]
    if parity:assert all((sum(x)-sum(y))%2==0 for x,y in zip(pins(n,L),pins(n,R)))
    D=np.empty((N,w),np.uint64);C=np.empty(N,np.int32)
    for i in range(0,N,32768):
        vals=X[i:i+32768]; xp=vals.sum(1)%2
        rows=[]
        for j,(p,h) in enumerate(zip(candidates(n,L,vals,M),xp)):
            z=p&par[h] if parity else p
            C[i+j]=z.bit_count()
            rows.append(z.to_bytes(w*8,'little'))
        D[i:i+len(vals)]=np.frombuffer(b''.join(rows),dtype=np.uint64).reshape(len(vals),w)
    if not C.min():raise ValueError('empty domain')
    B=np.zeros((dmax+1,m,w),np.uint64)
    for i in range(0,m,128):
        cost=np.bitwise_count(P[i:i+128,None,:]^P[None,:,:]).sum(2)
        for d in set(steps):
            values=np.packbits(cost<=d,axis=1,bitorder='little')
            B[d,i:i+len(values)].view('u1')[:,:values.shape[1]]=values
    return Y,C,D,B,P
def test(v,steps,groups,tag,scale=1,seed=0,cap=30,rounds=3,dur=40,parity=True,extra=None):
    now=time.monotonic;t=now()
    n,L,R=terms(v,scale)
    X,E=box(L,steps,groups);N=len(X)
    print(tag,scale,N,len(E),'time',round(now()-t,3),flush=True)
    Y,C,D,B,P=lists(n,L,R,X,steps,parity)
    base=np.argsort(C,kind='stable').astype(np.int32)
    stats=np.zeros(8,np.int32)
    Z=np.empty(N,np.int32)
    def initial(c,d,o,mode,lim):
        return libgrid.initial(N,len(Y),len(E),ptr(E),ptr(c),ptr(d),ptr(B),ptr(o),ptr(Z),
                   seed,lim,mode,ptr(stats))
    rc=initial(C,D,base,-1,cap)
    print(tag,'prune',rc,C.sum(),int(C.max()),(C==1).sum(),stats[:3].tolist(),round(now()-t,2),flush=True)
    if rc:return False
    for it0 in range(rounds):
        order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
        c=C.copy();d=D.copy()
        if extra is not None:extra(c,d,X,Y)
        rc=initial(c,d,order,it0%4,min(7,cap))
        del c,d
        print(tag,'initial',rc,stats[:3].tolist(),round(now()-t,3),flush=True)
        if rc:return
        for mode in [1,0,3]:
            out=np.empty(N,np.int32)
            r=libgrid.improve(N,len(Y),len(E),ptr(E),ptr(C),ptr(D),ptr(B),P.shape[1],ptr(P),ptr(Z),ptr(out),seed+13,mode,3000000,dur,ptr(stats))
            print(tag,'improve',mode,r,stats[:6].tolist(),round(now()-t,3),flush=True)
            if r<0:return False
            Z=out
            if tag.startswith('lift_') and r>0:
                np.savez(f'tmp/near_{tag}.npz',q=v,X=X,Z=Y[Z],seed=seed,k=scale,steps=steps,groups=groups,errors=r)
            if r==0:
                assert (Z>=0).all()
                for i in range(0,len(E),65536):
                    a,b,h=E[i:i+65536].T
                    gap=np.bitwise_count(P[Z[a]]^P[Z[b]]).sum(1)
                    assert (gap<=h).all()
                print('success',tag,round(now()-t,3),flush=True)
                np.savez(f'tmp/grid_{tag}.npz',X=X,Z=Y[Z],k=scale,q=v,steps=steps,groups=groups)
                return True
        seed+=617
    return None
def trial(name):
    if name.startswith('ju'):
        q=getvec(name,'real')
        n,L,R=terms(q)
        return test(q,[a for m,a in L],[a for m,a in L],name,cap=10,dur=20)
    if name.startswith('b01_'):
        i=int(name.split('_')[1])
        q=json.loads(Path('tmp/tf_b01.jsonl').read_text().splitlines()[i])['q']
        n,L,R=terms(q,2)
        return test(q,[a for m,a in L],[1]*len(L),name,scale=2,dur=15)
    q=hipvec('F7');n,L,R=terms(q)
    if name in ('half','halfeq'):
        step=[math.gcd(a,2) for m,a in L]
        return test(q,step,[0]*len(L) if name=='half' else step,name,cap=18)
    step=[1]*len(L)
    if name.startswith("split"):
        # identify the one unsplit matching m and the two split stars
        _,m,x,y=name.split('_')
        step[int(m)]=2
        for i in range(4):
            if i not in (int(x),int(y)):step[i+10]=2
        return test(q,step,step,name,cap=18,dur=25)
    raise ValueError(name)
if __name__=='__main__':
    for tag in sys.argv[1:]:
        try:trial(tag)
        except Exception as exc:print('error',tag,repr(exc),flush=True)
