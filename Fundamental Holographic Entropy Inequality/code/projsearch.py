from gridsolve import *
from planfold import plan,projection
from boxcheck import data
def run(j=1,which=-1,seed=123,cap=21,rounds=3,dur=25,fix=0):
    v=projection(json.loads(Path('records/T8.json').read_text()),j)
    n,L,R=terms(v)
    steps=[a for m,a in L] if which==-1 else list(plan(v)[which][1])
    tag=f'T8drop{j}_plan{which}'
    path='tmp/'+tag+'.bits.gz'
    src=Path('tmp/grid_'+tag+'.npz')
    def extra(c,d,X,Y):
        if not fix:return
        with np.load(f'tmp/grid_T8drop{j}_real.npz') as f:
            old=grid_id(f['X'],L); labels=grid_id(f['Z'],R)
        ids=grid_id(X,L)
        i=ids.searchsorted(old)
        assert np.array_equal(old,ids[i])
        yy=grid_id(Y,R);o=yy.argsort()
        z=o[yy[o].searchsorted(labels)]
        assert np.array_equal(yy[z],labels)
        d[i]=0;d[i,z//64]=np.uint64(1)<<(z%64).astype('uint64')
        c[i]=1
    if not src.exists():test(v,steps,steps,tag,seed=seed,cap=cap,rounds=rounds,dur=dur,extra=extra)
    if not src.exists():print('unresolved',tag);return
    with np.load(src) as f:z=f['Z']
    T=np.zeros((len(z),sum(b for m,b in R)),np.uint8)
    i=0
    for t,(S,b) in enumerate(R):
        T[:,i:i+b]=np.arange(b)<z[:,t,None];i+=b
    meta=dict(vector=v,k=1,steps=steps,groups=steps,format='bits-le')
    Path(path).write_bytes(gzip.compress(json.dumps(meta).encode()+b'\n'+np.packbits(T,axis=1,bitorder='little').tobytes(),mtime=0))
    _,stats=data(v,path,steps,steps,1)
    print('checked',tag,stats,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
