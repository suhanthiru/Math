"""Write rounded factors and degree coefficients. Numerical discovery only."""
import zlib,hashlib
from gram import *
def emit(name,factors,w,info):
    stream=bytearray()
    b=(ROOT/'correia'/'cert.bin').read_bytes();off=40960
    for V in factors:
        k,j,n,d=struct.unpack_from('<4i',b,off)
        off+=16+4*n
        base=np.frombuffer(b,'<i4',n*d,off).reshape(n,d).astype('i8')*1000
        off+=4*n*d
        assert V.shape==base.shape
        delta=np.rint(V*5.e10).astype('i8')-base
        assert abs(delta).max()<2**55
        stream.extend(delta.astype('<i8').tobytes())
    assert off==len(b)
    z=zlib.compress(stream,5)
    print("Packed factor adjustment",len(z))
    Path(name+'.z').write_bytes(z)
    record=dict(info)
    record['shift']=[0,0,0]
    record['width']=8
    record['factors_sha256']=hashlib.sha256(z).hexdigest()
    record['delta']={str(int(k)):round(float(f)*1.e11) for k,f in zip(values,w,strict=True)}
    Path(name+'.json').write_text(json.dumps(record,separators=(',',':')))
def trial(name='trial',original='first039'):
    a=np.load(name+'.npz')
    info=json.loads(Path(original+'.json').read_text())
    w=np.array([info['delta'][str(i)]/1.e11 for i in values])+a['w']
    atlas=Atlas()
    V=[b.V*(1+info['shift'][b.k//2]*1.e-12)+a.get('V%d'%j,0) for j,b in enumerate(atlas.blocks)]
    emit(name,V,w,info)
if __name__=='__main__':trial(*sys.argv[1:])
