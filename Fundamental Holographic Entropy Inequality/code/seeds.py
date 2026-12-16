"""Use pinned catalogue maps as starting points for integer search.
Only the new, independently verified tables are relied on for the 44 exceptions.
"""
import numpy as np,json,time,sys,base64,math
from pathlib import Path
from encode import terms,vertices,pins
def rational(row,q,X):
    obj=json.loads(Path(f'tmp/seed{row}.json').read_text())
    assert tuple(map(int,obj['inequality']['coefficients']))==tuple(q)
    s=obj['function']['seed']
    n,L,R=terms(q)
    if s['kind']=='compatible-count-table':
        assert s['rows']['encoding']=='reduced-rationals'
        def decode():
            v=0;shift=0
            for b in base64.b64decode(s['rows']['data']):
                v|=(b&127)<<shift
                if b<128:
                    yield v
                    shift=v=0
                else:shift+=7
            assert shift==0
        Y=np.fromiter(decode(),dtype=np.int64).reshape(len(X),1+len(R))
        return Y[:,1:]/Y[:,0,None]
    assert s['kind']=='compatible-scalar-dag'
    T=np.array(s['terminals'],dtype=np.int64)
    A=np.array(s['nodes'],dtype=np.int32)
    roots=np.array(s['roots'],np.int32)
    Y=np.empty((len(X),len(R)))
    for u in range(0,len(X),4096):
        V=X[u:u+4096]>0
        W=np.tile(roots,(len(V),1))
        rows=np.arange(len(V))[:,None]
        for i in range(len(L)):
            b=W-len(T)
            if b.max()<0:break
            K=np.maximum(0,b)
            W=np.where(b<0,W,A[K,1+V[rows,A[K,0]]])
        Y[u:u+len(V)]=T[W]/int(s['scale'])
    return Y
def source(L):
    X=np.asarray(list(vertices(L,'real')),np.uint8)
    ids=np.arange(len(X),dtype=np.int32)
    code=(X>0)@(1<<np.arange(len(L),dtype=np.int32))
    assert np.all(code[1:]>code[:-1])
    edges=[]
    for i,(m,w) in enumerate(L):
        hi=ids[X[:,i]>0]
        key=code[hi]-(1<<i)
        lo=np.searchsorted(code,key)
        valid=code[lo]==key
        E=np.empty((int(valid.sum()),3),np.int32)
        E[:,0]=hi[valid];E[:,1]=lo[valid];E[:,2]=w
        edges.append(E)
    return X,np.concatenate(edges)
def folded(Y,R):
    Y=Y.copy()
    for i,(m,b) in enumerate(R):
        for j,(p,w) in enumerate(R):
            if i<j and not m&p:
                d=np.minimum(Y[:,i],Y[:,j])
                Y[:,i]-=d;Y[:,j]-=d
    for i,(m,b) in enumerate(R):
        for j,(p,w) in enumerate(R):
            if i!=j and m&p==m:
                d=np.minimum(Y[:,i],w-Y[:,j])
                Y[:,i]-=d;Y[:,j]+=d
    assert Y.min()>-1e-6
    return Y
def loss(E,Y):
    return np.concatenate([(np.abs(Y[A[:,0]]-Y[A[:,1]]).sum(1)-A[:,2]) for A in np.array_split(E,1+len(E)//32768)])
def trial(j):
    row=j['row'];q=j['vector']; n,L,R=terms(q)
    X,E=source(L)
    Y=rational(row,q,X)
    assert loss(E,Y).max()<1e-5
    for x,y in zip(pins(n,L),pins(n,R)):
        a=np.flatnonzero((X==x).all(1))
        assert (Y[a]==y).all() and len(a)==1
    F=folded(Y,R)
    assert loss(E,F).max()<1e-5
    print(row,len(X),len(E),end=' ')
    for U in [Y,F]:
        R0=U.round();r=(np.abs(R0-U)>1e-7).sum(1);g=loss(E,R0)
        print(int((r>0).sum()),round(r.mean(),1),int(r.max()),int((g>0).sum()),int(g.max()),end=' ')
    print(flush=True)
    np.savez(f'tmp/seedwork_{row}.npz',X=X,Y=F,E=E)
def get():
    return json.load(open('records/nonunit.json'))
if __name__=='__main__':
    start=time.monotonic()
    for j in get():
        if len(sys.argv)==1 or str(j['row']) in sys.argv[1:]:
            trial(j)
    print('seconds',round(time.monotonic()-start,3),flush=True)
