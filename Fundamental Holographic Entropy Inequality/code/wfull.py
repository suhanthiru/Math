from hsearch import *
def extend(filename='W8',equal=True):
    v=json.load(open('records/'+filename+'.json'))
    n,L,R=terms(v,2)
    tag='lift_'+filename+('_equal' if equal else '_unit')
    steps=[a if equal else 2 for S,a in L]
    groups=steps[:]
    gridsolve.lists=lists
    if Path(f'tmp/grid_{tag}.npz').exists() or test(v,steps,groups,tag,scale=2,seed=341,cap=18,rounds=1,dur=100):
        z=np.load(f'tmp/grid_{tag}.npz')['Z']
        T=np.empty((len(z),sum(b for _,b in R)),dtype=np.uint8)
        pos=0
        for i,(m,a) in enumerate(R):
            T[:,pos:pos+a]=z[:,i,None]>np.arange(a)
            pos+=a
        meta=dict(vector=v,k=2,steps=steps,groups=groups,format='bits-le')
        path=f'tmp/yes_{tag}.bits.gz'
        Path(path).write_bytes(gzip.compress(json.dumps(meta).encode()+b'\n'+np.packbits(T,axis=1,bitorder='little').tobytes(),mtime=0))
        _,st=data(v,path,steps,groups,2)
        print('CHECKED',tag,st,flush=True)
if __name__=='__main__':extend()
