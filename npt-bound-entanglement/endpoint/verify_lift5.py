"""Independent norm-bounded replay of a fifth-order four-qutrit certificate.
Computes all blocks, including the simultaneous symmetric-slot projections.
"""
from bound5 import *
from fractions import Fraction as F
import sys,os,platform,scipy,flint

def field(folder,r,i,src):
    c=(0,1,1,2,2)[i]
    A=np.empty(shape(r))
    n,k,peak=gram_field(folder/(src+str(i)+'.npz'),r,c,A,verbose=False)
    assert np.isfinite(n+k) and max(peak)<50000
    # Each Gram assembly step and stabilizer average.
    e=(2.5*u)*k+1.e-55
    if c:
        T=crossing(3,r,c);Q=crossing(2,r,c)
        assert max(x[0] for x in comps(T))<=13 and len(Q)<=42
        B=np.full_like(A,np.nan)
        tr4(A,B,T,Q)
        del A
        for start in range(0,len(B),200000):assert np.all(np.isfinite(B[start:start+200000]))
        A=B
        e+=5000*u*n+1.e-55
    print('crossed',src,i,'HS err',e,flush=True)
    return A,e
def cutbound(folder,r,i,src,frames=None):
    t=perf_counter()
    A,e=field(folder,r,i,src)
    V={}
    for L in (all_labels(r) if frames is None else frames):
        X=Ball(read_block(A,r,L),e/sqrt(orbit_size(L))*1.001)
        if frames is None:
            T=Frame(sp.eye(len(X.a),format='csr'),0.,1.)
        else:T=frames[L]
        if i in (2,3,4):T=T.op(L,r)
        if i==4:T=T.op(L,r,r-3)
        V[L]=raw_comp(T,X,T).scale(1./sqrt(dd(L)))
        del X
    print('cut',r,src,i,'max error',max(x.e for x in V.values()),'secs',round(perf_counter()-t,2),flush=True)
    return V
def wide(folder):
    z=np.load(folder/'wide.npz',allow_pickle=False)
    v=float(z['etalarge'])
    assert 0<=v<=100.
    K={};c=defaultdict(float)
    for j,t in enumerate(z['Blabels']):
        L=parse(t)
        assert L not in K and L[:-1]==tuple(sorted(L[:-1]))
        H=z['B%d'%j]
        D=general_shape(L,4,True)
        assert H.dtype==np.float64 and H.shape==(prod(D),)*2
        K[L]=stabilizer(H,L,D)
        c[L[:-1]]+=fro(H)
    W={L:Ball(M,400*u*c[L[:-1]]+1.e-70) for L,M in qremove(K,4).items()}
    return v,W
def lower(folder,E):
    F=goodframes(folder,4)
    A=[cutbound(folder,4,i,'L') for i in range(4)]
    B=[cutbound(folder,4,i,'D') for i in range(4)]
    G={};H={};Y={};Z={}
    J=E['eta']
    eta,R=wide(folder)
    for L in all_labels(4):
        n=prod(raw_dim(L,4))
        P=Frame(sp.eye(n,format='csr'),0.,1.)
        t=bounded_tests(L,4,P,E)
        Y[L]=t['gauge']+t['a']+t['b']+sum(x[L] for x in A)
        V=t['c']+t['q'].scale(2.)
        N=V+t['M'].scale(J)
        U=N+sum(y[L]-x[L] for x,y in zip(A,B)).scale(1./E['cap'])
        if L in F:
            g=E['g'].get(L,Ball(np.zeros((n,n)),0.)).sym()
            w=E['b']/sqrt(162.)
            G[L]=raw_comp(F[L],g-U,F[L]).scale(w)
            S=F[L].op(L,4)
            H[L]=raw_comp(F[L],(g-V).scale(w)-t['M'].scale(eta),F[L])+nested(L,4,S,R,S,True)
    E['lower']=Y
    print('lower error high',max(x.e for x in Y.values()),flush=True)
    return report('a',G),report('a without cap',H)
def equality(folder,E,fr):
    C={};T={}
    for L,U in fr.items():
        v=bounded_tests(L,5,U,E)
        C[L]=v['M']+(v['gauge']-v['a']+v['b']+v['c']).scale(E['b'])
        T[L]=v['q'].scale(-2.*E['b'])
    print('top error high',max(x.e for x in C.values()),flush=True)
    return C,report('b',T)
def verify(folder):
    if not __debug__:raise RuntimeError('Enable assertions')
    t=perf_counter()
    print(platform.platform(),sys.version,'numpy',np.__version__,'scipy',scipy.__version__,'flint',flint.__version__,flush=True)
    assert np.finfo(np.float64).eps==2*u and sys.float_info.rounds==1
    np.seterr(over='raise',invalid='raise',divide='raise')
    E=safe_extra(folder)
    print('scale',E['b'],'eta',E['eta'],flush=True)
    x,y=lower(folder,E)
    f=goodframes(folder,5)
    C,h=equality(folder,E,f)
    print('before top Gram',x,y,h,'secs',round(perf_counter()-t,2),flush=True)
    for i in (1,2,3,4):
        A=cutbound(folder,5,i,'v',f)
        for L in f:C[L]=C[L]+A[L].scale(E['b'])
        print('top after',i,'error high',max(v.e for v in C.values()),'secs',round(perf_counter()-t,2),flush=True)
    z=report('negative slack',{L:-V for L,V in C.items()})
    print('upper bounds before frame metric correction',x,y,h,z,flush=True)
    assert x<.03599 and y<.78999 and h<.05099 and z<.0000006919
    # Fixed rational weakenings after the symmetric frame estimate.
    a,b0,c0,z0=map(F,('0.036','0.79','0.051','0.000000692'))
    assert all(F(float(val))+F('1e-17')<target*F('0.9999999') for val,target in zip((x,y,h,z),(a,b0,c0,z0)))
    cap=F('.002096256')
    mu=z0/(1-b0-c0)
    assert mu<cap
    q=2*z0/(1-a-c0)
    print('verified metric-corrected upper bounds',a,b0,c0,z0,flush=True)
    print('coarse mu cap',mu,'q/p lower',-q,float(-q),flush=True)
    assert q<F('.00000152')
    tstar=F('.4999939')
    margin=(1-tstar)**3*(1-2*tstar)-16*tstar**4*F('.00000152')
    assert margin>F('5e-9')
    print('using graded bounds t',tstar,'margin',margin,float(margin),flush=True)
    print('wall seconds',round(perf_counter()-t,2),flush=True)
if __name__=='__main__':
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('five-certificate')
    import hashlib
    names={'frame4','frame5','extra','wide'}|{a+str(i+int(a=='v')) for a in ('L','D','v') for i in range(4)}
    files={a+'.npz' for a in names}
    for line in (folder/'sha256.txt').read_text(encoding='ascii').splitlines():
        digest,file=line.split()
        files.remove(file)
        assert hashlib.sha256((folder/file).read_bytes()).hexdigest()==digest
    assert not files
    print('checked archive manifest',len(names),'files')
    verify(folder)
