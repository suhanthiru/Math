from full8 import *
crosslib=ct.CDLL(str(Path('tmp/cross.dll').resolve()))
def run(prior='chain2',tag='cross1',seeds=()):
    a=Full(32)
    Z=np.load('tmp/'+prior+'.npy')
    assert Z.min()>=0
    if not seeds:seeds=sorted(f.stem for f in Path('tmp').glob('*.npy') if f.stat().st_size==Z.nbytes+128 and f.stem!=prior)
    U=np.empty((len(seeds),a.N),np.int32)
    for i,k in enumerate(seeds):
        U[i]=np.load('tmp/'+k+'.npy')
        print('source',i,k,'diff',np.count_nonzero(U[i]!=Z),'missing',np.count_nonzero(U[i]<0),flush=True)
    stats=np.zeros(12,np.int32)
    rc=crosslib.cross(a.N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(a.E),ptr(a.E),ptr(a.C),ptr(a.D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(Z),len(U),ptr(U),637,2*len(seeds),140,ptr(stats))
    print('res',rc,stats[:2],a.now(),flush=True)
    assert rc>=0 and a.quality(Z)==rc
    np.save('tmp/'+tag+'.npy',Z)
    if not rc:a.done(Z)
if __name__=='__main__':run(*sys.argv[1:3],seeds=sys.argv[3:])
