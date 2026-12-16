from projsearch import *
from itertools import combinations

def pair(q,a,b,mode,seed,dur,rounds):
    v=projection(projection(q,b),a)
    n,L,R=terms(v)
    assert n==6
    st=[u if mode=='full' else 1 for m,u in L]
    tag=f'T8drop{a}{b}_{mode}'
    path='tmp/'+tag+'.bits.gz'
    src=Path('tmp/grid_'+tag+'.npz')
    if Path(path).exists():return
    if not src.exists():test(v,st,st,tag,seed=seed,cap=22,rounds=rounds,dur=dur)
    if not src.exists():print('unresolved',tag);return
    with np.load(src) as f:z=f['Z']
    T=np.zeros((len(z),sum(b for m,b in R)),np.uint8)
    i=0
    for t,(S,w) in enumerate(R):
        T[:,i:i+w]=np.arange(w)<z[:,t,None];i+=w
    meta=dict(vector=v,k=1,steps=st,groups=st,format='bits-le')
    Path(path).write_bytes(gzip.compress(json.dumps(meta).encode()+b'\n'+np.packbits(T,axis=1,bitorder='little').tobytes(),mtime=0))
    _,stats=data(v,path,st,st,1)
    print('checked',tag,stats,flush=True)
if __name__=='__main__':
    q=json.loads(Path('records/T8.json').read_text())
    for a,b in combinations(range(9),2):
        pair(q,a,b,sys.argv[1],*map(int,sys.argv[2:]))
