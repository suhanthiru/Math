"""Convert search arrays into a compact, self-delimiting certificate."""
from gridsolve import *
from boxcheck import check,geometry,choice
def export(tag,name=None,target=None):
    with np.load(f'tmp/grid_{tag}.npz') as f:X,Z,v,k,steps,groups=[f[a] for a in ('X','Z','q','k','steps','groups')]
    v=v.tolist();k=int(k);steps=steps.tolist();groups=groups.tolist()
    n,L,R=terms(v,k)
    W=packed(R,Z)
    bits=sum(b for m,b in R)
    seq=grid_id(X,L)
    assert np.all(seq[1:]>seq[:-1])
    words,pins,bc,radix,st=geometry(v,steps,groups,k)
    assert bits==bc and np.array_equal(seq,np.fromiter((u for u,t in words()),dtype='uint64'))
    header=dict(vector=v,k=k,steps=steps,groups=groups,format='bits-le')
    raw=W.astype('<u8').view('u1')[:,:(bits+7)//8].tobytes()
    fn=target or f'certificates/F7_{tag}.bits.gz'
    Path(fn).write_bytes(gzip.compress(json.dumps(header,separators=(',',':')).encode()+b'\n'+raw,compresslevel=6,mtime=0))
    check(v,name or tag,fn,k=k)
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if tag.startswith('ju'):export(tag,'equal',f'certificates/{tag}_equal.bits.gz')
        else:export(tag)
