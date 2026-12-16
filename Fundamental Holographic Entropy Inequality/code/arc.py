"""Exploratory arc consistency over the folded RHS. Lists over the cap are skipped
entirely. Any putative failure must be transferred to an independent checker.
"""
from labels import *
import ctypes as ct, os
lib=ct.CDLL(str(Path('tmp/arc.dll' if os.name=='nt' else 'tmp/arc.so').resolve()))
def ptr(a):return ct.c_void_p(a.ctypes.data)
def packed(side,Y):
    assert sum(b for _,b in side)<=256
    q=np.zeros((len(Y),4),dtype=np.uint64)
    j=0
    for i,(_,b) in enumerate(side):
        for a in range(b):
            q[:,j//64]|=(Y[:,i]>a).astype(np.uint64)<<(j%64)
            j+=1
    return q
def domain_arrays(n,L,R,X,Y,cap=2000):
    M=sets(n,R,Y)
    N=len(X)
    sizes=np.zeros(N,dtype=np.int32)
    starts=np.zeros(N,dtype=np.int32)
    buf=np.empty(cap,dtype=np.int32)
    words=(len(Y)+63)//64
    data=bytearray()
    for i,p in enumerate(candidates(n,L,X,M)):
        starts[i]=len(data)//4
        s=lib.extract(p.to_bytes(8*words,'little'),words,ptr(buf),cap)
        if s>=0:
            sizes[i]=s
            data.extend(memoryview(buf[:s]).cast('B'))
        else:sizes[i]=cap+1
    return starts,sizes,np.frombuffer(data,dtype=np.int32)

def arc(rec,mode='real',cap=512,cache=False,sub=None,edges=None):
    n,L,R=terms(rec['vector'])
    row=rec['row']
    tm=time.monotonic()
    X=list(vertices(L,mode)) if sub is None else sub
    Y=output_labels(R)
    P=packed(R,Y)
    S,C,D=domain_arrays(n,L,R,X,Y,cap)
    init=C.copy()
    idx={x:i for i,x in enumerate(X)}
    E=np.array([(idx[x],idx[y],d) for x,y,d in (pairs(idx,mode) if edges is None else edges)
                if C[idx[x]]<=cap and C[idx[y]]<=cap],dtype=np.int32).reshape(-1,3)
    E=E[np.argsort(np.minimum(C[E[:,0]],C[E[:,1]]),kind='stable')]
    trace=np.empty((min(3000000,len(D)+10),2),dtype=np.int32)
    stamp=np.zeros(len(X),dtype=np.int32)
    clen=ct.c_int(0)
    m=lib.propagate(len(X),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D),cap,ptr(trace),
                    ct.byref(clen),len(trace),ptr(stamp))
    dt=time.monotonic()-tm
    print(row, 'points',len(X),'out',len(Y),'tested',int((C<=cap).sum()),len(E),'edges',
        'domains',int(init[init<=cap].sum()),'->',int(C[C<=cap].sum()),
        'unique',int((C==1).sum()),'updates',clen.value,'seconds',round(dt,2),
        'bad',m,flush=True)
    if m>=0:
        assert clen.value<=len(trace)
        core={m}
        for i,j in reversed(trace[:clen.value]):
            if int(i) in core:core.add(int(j))
        core=[X[i] for i in sorted(core)]
        print('CORE',len(core),core[:3],flush=True)
        Path(f'tmp/core_{row}_{mode}.json').write_text(json.dumps(dict(rec=rec,mode=mode,core=core)))
    if cache and m<0:
        np.savez(f'tmp/arc_{row}_{mode}.npz',X=np.array(X,dtype=np.int16),Y=Y,E=E,S=S,C=C,D=D,cap=cap)
    return m

if __name__=='__main__':
    rows=json.loads(Path('records/nonunit.json').read_text())
    if len(sys.argv)>1 and sys.argv[1]=='five':
        arc(json.loads(Path('records/five.json').read_text())[-1],'unit',4096,True)
    elif len(sys.argv)>1:
        for a in sys.argv[2:]:arc(next(r for r in rows if r['row']==int(a)),'real',int(sys.argv[1]),True)
    else:
        for r in sorted(rows,key=lambda r:size(terms(r['vector'])[2])):
            if size(terms(r['vector'])[2])>320000:continue
            if arc(r,cap=256)>=0:break
