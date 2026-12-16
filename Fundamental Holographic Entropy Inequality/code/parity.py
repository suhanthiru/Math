"""Exact necessary label restrictions with parity and output folding.
This is a search tool. A positive certificate needs only verify.py.
"""
from arc import *
from listsearch import getvec
from fold import grid_id

def enumerate_X(L,mode):
    if mode in ('real','unit'):
        X=np.empty((size(L,mode=='unit'),len(L)),dtype=np.uint8)
        for i,x in enumerate(vertices(L,mode)):X[i]=x
        assert i==len(X)-1
        return X
    if mode=='full':
        return (((np.arange(1<<len(L),dtype=np.int32)[:,None]>>np.arange(len(L),dtype=np.int32))&1).astype(np.uint8)
                *np.array([a for _,a in L],dtype=np.uint8))
    return np.asarray(list(vertices(L,mode)),np.uint8)

def grid_edges(X,L,mode):
    # X in ascending mixed-radix order.
    code=grid_id(X,L)
    assert np.all(code[1:]>code[:-1])
    delta=1
    for i,(_,a) in enumerate(L):
        d=1 if mode=='unit' else a
        right,=np.nonzero(X[:,i])
        targets=code[right]-delta*d
        left=np.searchsorted(code,targets)
        ok=code[left]==targets
        e=np.empty((int(ok.sum()),3),np.int32)
        e[:,0]=right[ok];e[:,1]=left[ok];e[:,2]=d
        yield e
        delta*=a+1

def compute(row,mode,cap=5000,enable=True,save=True,rec=None,domain=None,scale=1):
    t=time.monotonic()
    v=getvec(row,mode) if rec is None else rec
    n,L,R=terms(v,scale)
    X=enumerate_X(L,mode) if domain is None else domain
    Y=output_labels(R,1200000)
    P=packed(R,Y)
    N=len(X)
    print(row,mode,'input',N,'output',len(Y),flush=True)
    M=sets(n,R,Y)
    yp=Y.sum(axis=1,dtype=np.int32)&1
    if enable:
        assert all((sum(x)-sum(y))%2==0 for x,y in zip(pins(n,L),pins(n,R)))
    par=[int.from_bytes(np.packbits(yp==h,bitorder='little').tobytes(),'little') for h in range(2)]
    C=np.zeros(N,dtype=np.int32)
    S=np.zeros(N,dtype=np.int32)
    buf=np.empty(cap,dtype=np.int32)
    words=(len(Y)+63)//64
    data=bytearray()
    xp=X.sum(axis=1,dtype=np.int32)&1
    for i,p in enumerate(candidates(n,L,X,M)):
        S[i]=len(data)//4
        if enable:p &=par[xp[i]]
        s=lib.extract(p.to_bytes(8*words,'little'),words,ptr(buf),cap)
        if s>=0:
            C[i]=s
            data.extend(memoryview(buf[:s]).cast('B'))
        else:C[i]=cap+1
        if len(data)>300000000:raise MemoryError('list cap')
    D=np.frombuffer(data,dtype=np.int32)
    print(row, 'candidates',len(D),'skipped',int((C>cap).sum()),'max',C.max(),'empty',int((C==0).sum()),'sec',round(time.monotonic()-t,2),flush=True)
    if not C.min():
        print('EMPTY',X[C.argmin()].tolist(),flush=True);return False
    E=np.concatenate(list(grid_edges(X,L,mode)))
    if (C>cap).any():E=E[(C[E[:,0]]<=cap)&(C[E[:,1]]<=cap)]
    E=E[np.argsort(np.minimum(C[E[:,0]],C[E[:,1]]),kind='stable')]
    trace=np.empty((min(5000000,len(D)+10),2),dtype=np.int32)
    stamp=np.zeros(len(X),dtype=np.int32)
    clen=ct.c_int(0)
    m=lib.propagate(N,len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D),cap,ptr(trace),ct.byref(clen),len(trace),ptr(stamp))
    print(row,'after AC',len(E),'edges',int(C[C<=cap].sum()),'labels','single',int((C==1).sum()),
        'max',C.max(),'changes',clen.value,'sec',round(time.monotonic()-t,2),'bad',m,flush=True)
    if m>=0:
        if clen.value<=len(trace):
            core={m}
            for i,j in reversed(trace[:clen.value]):
                if int(i) in core:core.add(int(j))
            core=X[sorted(core)].tolist()
            print('CORE',len(core),core[:2],flush=True)
            Path(f'tmp/core_{row}_{mode}_par.json').write_text(json.dumps(dict(vector=v,mode=mode,core=core)))
        return False
    if save:
        s2=np.zeros_like(S)
        val=np.minimum(C,cap+1).copy()
        val[C>cap]=0
        np.cumsum(val[:-1],out=s2[1:])
        d2=np.empty(int(val.sum()),dtype=np.int32)
        for p,q,c in zip(S.tolist(),s2.tolist(),val.tolist()):d2[q:q+c]=D[p:p+c]
        np.savez(f'tmp/par_{row}_{mode}.npz',X=X,Y=Y,E=E,S=s2,C=C,D=d2,cap=cap)
    return True

if __name__=='__main__':
    for row in sys.argv[3:]:
        compute(row,sys.argv[1],int(sys.argv[2]))
