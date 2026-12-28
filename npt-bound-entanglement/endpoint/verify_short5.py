"""Supplement to verify_lift5. Recompute the whole operator with two
additional negative Gram terms, slightly changed equation tests and
a more accurate evaluation of the large transpose terms.
"""
from precise_cut5 import *
import hashlib
def hashes(folder,names):
    b={a+'.npz' for a in names}
    for line in (folder/'sha256.txt').read_text(encoding='ascii').splitlines():
        dig,f=line.split()
        b.remove(f)
        assert hashlib.sha256((folder/f).read_bytes()).hexdigest()==dig
    assert not b
def fullcheck(folder,adjust,log_folder=None):
    if not __debug__:raise RuntimeError('Enable assertions')
    t=perf_counter()
    print(platform.platform(),sys.version,'numpy',np.__version__,'scipy',scipy.__version__,'flint',flint.__version__,flush=True)
    assert np.finfo(np.float64).eps==2*u and sys.float_info.rounds==1
    np.seterr(over='raise',invalid='raise',divide='raise')
    names={'frame4','frame5','extra','wide'}|{a+str(i+int(a=='v')) for a in ('L','D','v') for i in range(4)}
    hashes(folder,names)
    hashes(adjust,('U1','U3','offset'))
    print('checked',len(names)+3,'files',flush=True)
    E=safe_extra(folder)
    f=goodframes(folder,5)
    with_change(adjust,E,f)
    x,y=lower(folder,E)
    C,h=equality(folder,E,f)
    U=two_signs(adjust,f)
    for L in C:C[L]=C[L]+U[L].scale(E['b'])
    print('before large cuts',x,y,h,'sec',perf_counter()-t,flush=True)
    for i in (1,2,3,4):
        Q=strict_cut(folder,i,f)
        for L in f:C[L]=C[L]+Q[L].scale(E['b'])
        print('accumulated',i,'error',max(a.e for a in C.values()),'sec',perf_counter()-t,flush=True)
        if log_folder is not None:
            write_blocks(log_folder/('strict%d.npz'%i),{L:a.a for L,a in Q.items()})
            np.save(log_folder/('err%d.npy'%i),np.array([a.e for a in Q.values()]))
    z=report('negative slack',{L:-a for L,a in C.items()})
    print('before metric',x,y,h,z,'elapsed',perf_counter()-t,flush=True)
    return x,y,h,z
def conclude(vals):
    a,b,c,z=map(F,('0.036','0.79','0.051','0.0000000113'))
    assert all(F(float(v))+F('1e-17')<w*F('0.9999999') for v,w in zip(vals,(a,b,c,z)))
    mu=z/(1-b-c)
    assert mu<F('0.002096256')
    floor=2*z/(1-a-c)
    assert floor<F('0.0000000248')
    t=F('0.4999999')
    margin=(1-t)**3*(1-2*t)-16*t**4*F('0.0000000248')
    assert margin>F('2e-10')
    print('verified metric-corrected bounds',a,b,c,z,'coarse mu',mu,'q/p lower',-floor,float(-floor))
    print('with graded inequalities at t',t,'margin',margin,float(margin),flush=True)
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    if len(sys.argv)==3:args=list(map(Path,sys.argv[1:]))
    else:args=[root/'five-certificate',root/'five-extra']
    conclude(fullcheck(*args))
