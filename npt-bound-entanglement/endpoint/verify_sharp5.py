"""Bounded binary64 replay with split dot products of length-dependent precision."""
from split_frames5 import *
from verify_short5 import hashes

def large_cut(folder,i,frames):
    r=5;t=perf_counter()
    A,e=sharp_field(folder,r,i)
    V={}
    for L,J in frames.items():
        X=Ball(read_block(A,r,L),e/sqrt(orbit_size(L))*1.001)
        T=J
        if i in (2,3,4):T=T.op(L,r)
        if i==4:T=T.op(L,r,r-3)
        V[L]=precise_comp(T,X).scale(1./sqrt(dd(L)))
        del X
    print('split cut',i,'max error',max(x.e for x in V.values()),'secs',round(perf_counter()-t,2),flush=True)
    return V

def sharp_upper(X):
    Y=X.a
    assert np.array_equal(Y,Y.T) and len(Y)<400
    n=len(Y)
    c=float(la.eigvalsh(Y)[-1])+2.e-14
    M=c*np.eye(n)-Y
    R=la.cholesky(M,lower=True,check_finite=True)
    H,h=densegram(R)
    d=fro(M-H)+3*u*(fro(M)+fro(H))+h
    a=1.0001*(X.e+d)+3*u*abs(c)+1.e-60
    assert np.isfinite(c) and np.isfinite(a) and a>=0
    return c+a,c,X.e,d

def last_test(C):
    x=[(sharp_upper(-v),L) for L,v in C.items()]
    t=max(x)
    print('test negative slack',len(x),'upper',t[0][0],'worst',t,'max components',np.max([a for a,l in x],axis=0).tolist(),flush=True)
    return t[0][0]

files={'frame4','frame5','extra','wide','U1','U3'}|{a+str(i+int(a=='v')) for a in ('L','D','v') for i in range(4)}
def bounded(folder,log_folder=None):
    if not __debug__:raise RuntimeError('Enable assertions')
    t=perf_counter()
    print(platform.platform(),sys.version,'numpy',np.__version__,'scipy',scipy.__version__,'flint',flint.__version__,flush=True)
    assert np.finfo(np.float64).eps==2*u and sys.float_info.rounds==1
    np.seterr(over='raise',invalid='raise',divide='raise')
    hashes(folder,files)
    print('checked',len(files),'files',flush=True)
    E=safe_extra(folder)
    x,y=lower(folder,E)
    f=accurate_frames(folder,5)
    C,h=equality2(folder,E,f)
    U=two_signs(folder,f)
    for L in C:C[L]=C[L]+U[L].scale(E['b'])
    print('before large cuts',x,y,h,'sec',perf_counter()-t,flush=True)
    if log_folder is not None:
        write_blocks(log_folder/'before.npz',{L:a.a for L,a in C.items()})
        np.save(log_folder/'before.npy',np.array([a.e for a in C.values()]))
    for i in (1,2,3,4):
        Q=large_cut(folder,i,f)
        for L in f:C[L]=C[L]+Q[L].scale(E['b'])
        print('accumulated',i,'error',max(a.e for a in C.values()),'sec',perf_counter()-t,flush=True)
        if log_folder is not None:
            write_blocks(log_folder/('split%d.npz'%i),{L:a.a for L,a in Q.items()})
            np.save(log_folder/('err%d.npy'%i),np.array([a.e for a in Q.values()]))
    z=last_test(C)
    print('before metric',x,y,h,z,'elapsed',perf_counter()-t,flush=True)
    return x,y,h,z

def conclude(vals):
    a,b,c,z=map(F,('0.036','0.79','0.051','0.000000000113'))
    assert all(F(float(v))+F('1e-20')<w*F('0.9999999') for v,w in zip(vals,(a,b,c,z)))
    mu=z/(1-b-c)
    assert mu<F('0.002096256')
    floor=2*z/(1-a-c)
    assert floor<F('0.000000000248')
    t=F('0.499999999')
    margin=(1-t)**3*(1-2*t)-16*t**4*F('0.000000000248')
    assert margin>F('2e-12')
    print('verified metric-corrected bounds',a,b,c,z,'coarse mu',mu,'q/p lower',-floor,float(-floor))
    print('with graded inequalities at t',t,'margin',margin,float(margin),flush=True)
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    conclude(bounded(Path(sys.argv[1]) if len(sys.argv)>1 else root/'five-sharp'))
