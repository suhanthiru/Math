"""Tests of the 9 projections of T8 by isolating one terminal."""
from gridsolve import *
from drops import project
from boxcheck import data
import gc
def run(k,mode='real'):
    q=json.loads(Path('records/T8.json').read_text())
    v=project(q,[k])
    assert any(v) and math.gcd(*v)==1
    n,L,R=terms(v);assert n==7
    tag='T8drop'+str(k)+'_'+mode
    st=[1 if mode=='unit' else b for S,b in L];g=st[:] if mode=='full' else [0]*len(st)
    print('test',k,mode,sum(st),len(st),len(R),flush=True)
    src=Path('tmp/grid_'+tag+'.npz')
    if not src.exists():
        test(v,st,g,tag,seed=783,cap=24,rounds=3,dur=25)
    if not src.exists():
        print('unresolved',k,flush=True);return
    z=np.load(src)['Z']
    T=np.zeros((len(z),sum(b for m,b in R)),np.uint8)
    i=0
    for j,(S,b) in enumerate(R):
        T[:,i:i+b]=np.arange(b)<z[:,j,None];i+=b
    meta=dict(vector=v,k=1,steps=st,groups=g,format='bits-le')
    path='tmp/'+tag+'.bits.gz'
    Path(path).write_bytes(gzip.compress(json.dumps(meta).encode()+b'\n'+np.packbits(T,axis=1,bitorder='little').tobytes(),mtime=0))
    _,stats=data(v,path,st,g,1)
    print('checked',k,mode,stats,flush=True)
if __name__=='__main__':
    for i in [int(k) for k in sys.argv[2:]] or [0,7,8,3,4,6,2,5,1]:
        try:run(i,sys.argv[1])
        except (ValueError,MemoryError):print('over limit',i,flush=True)
        gc.collect()
