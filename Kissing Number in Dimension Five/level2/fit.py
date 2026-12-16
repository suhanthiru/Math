"""Solve the sampled problem. The saved primal weights require a separate exact check."""
import argparse, sys, time
from atoms import BASE,cuts
from condition import *
from support import load,save
from ipm import *

def write_checkpoint(source,destination):
    """Windows may briefly hold open the previous NPZ during an audit."""
    for attempt in range(25):
        try:
            source.replace(destination)
            return
        except PermissionError:
            time.sleep(.08)
    print('old checkpoint open, leaving new data at',source,flush=True)

def problem(d1,d2,xs,w,cut,whiten='base',shift=0.,extra=None,edge=-1,hybrid=None,energy=0,maxek=10,harmonic=0):
    K=Kernel(d1,d2)
    L=equilibrate(K,xs,w,mode=whiten)
    blocks=[]
    if edge>=0:
        from multiplier import append_blocks
        extra,blocks,_=append_blocks(K,xs,w,edge,bool(cut))
        if cut:extra[:,-1]*=100./cut
    if extra is None:extra=cuts(xs)[:,None]/cut if cut else np.empty((len(w),0))
    if harmonic:
        from harmonic import blocks as harmonic_blocks
        kc=K.n+sum(b.size for b in blocks)
        Z,B,meta=harmonic_blocks(xs,w,0,harmonic,kc,maxek)
        extra=np.column_stack([extra[:,:kc-K.n],Z,extra[:,kc-K.n:]])
        blocks+=B
        del Z
    if energy:
        from energy import blocks as energy_blocks
        kc=K.n+sum(b.size for b in blocks)
        Z,B,meta=energy_blocks(xs,w,0,energy,kc,maxek)
        extra=np.column_stack([extra[:,:kc-K.n],Z,extra[:,kc-K.n:]])
        blocks+=B
        del Z
    storage=None
    if hybrid is not None:
        if getattr(hybrid,'packed',False):
            from packed import PackedRows
            storage=PackedRows((len(w),K.n+extra.shape[1]),chunk=hybrid.chunk,max_gb=hybrid.vram,block=hybrid.panel,
                               digits=hybrid.tensor or 7,slim=hybrid.slim)
        elif getattr(hybrid,'tensor',0):
            from tensorrows import TensorRows
            storage=TensorRows((len(w),K.n+extra.shape[1]),chunk=hybrid.chunk,max_gb=hybrid.vram,block=hybrid.panel,digits=hybrid.tensor)
        else:
            from gpuip import SplitRows
            storage=SplitRows((len(w),K.n+extra.shape[1]),chunk=hybrid.chunk,max_gb=hybrid.vram,block=hybrid.panel)
    A,e=make_sdp(K,xs,w,L,float,extra,storage=storage)
    cone=Cone(K.blocks+blocks,len(e))
    c=np.zeros(len(w));c[0]=1
    e-=shift*cone.ones
    return K,L,A,e,cone,c

def run(opt,extra=None,method=Equations):
    t=time.monotonic()
    scratch=BASE/'scratch'
    xs,w=load(scratch/(opt.data+'.npz'))
    print('fit',opt,flush=True)
    if opt.buckets:
        from grid import columns
        if opt.edge>=0 or opt.cut:raise ValueError('bucket mode uses --edge -1 --cut 0')
        extra,_=columns(xs,w)
    K,L,M,e,cone,c=problem(opt.d1,opt.d2,xs,w,opt.cut,opt.whiten,opt.shift,extra,opt.edge,opt if opt.hybrid else None,opt.energy,opt.maxek,opt.harmonic)
    print('built',(len(w),len(e)),'cone dim',cone.dim,'time',time.monotonic()-t)
    A=M if opt.hybrid else Rows(M)
    if opt.hybrid:
        if opt.packed:
            from packed import PackedSystem
            method=PackedSystem
        else:
            from gpuip import DeviceSystem
            method=DeviceSystem
    elif opt.gpu:
        from device import CuRows
        A=CuRows(M,chunk=opt.chunk)
    del M
    print('backend ready',type(A).__name__,'elapsed',time.monotonic()-t)
    best=-1
    start=0;initial=None
    if opt.introduce:
        with np.load(scratch/(opt.data+'.npz')) as f:
            origin=f['origin']
        ids=origin>=0
        assert ids[0] and len(ids)==len(w) and all(w[~ids]==0)
        with np.load(scratch/(opt.introduce+'-state.npz')) as f:
            p=f['p'];y=f['y'];oldx=f['x'];olds=f['s']
        assert len(y)==len(e) and not opt.resume
        x=np.empty(len(w));s=np.empty_like(x)
        x[ids]=oldx[origin[ids]];s[ids]=olds[origin[ids]]
        mu=(p@y+oldx@olds)/(len(oldx)+cone.dim)
        price=(-c-A.right(y))[~ids]
        s[~ids]=np.maximum(opt.slack,np.abs(price))
        x[~ids]=np.minimum(opt.mass,mu*opt.cross/s[~ids])
        if opt.inflate:
            # Reopen the old nearly complementary faces when the inserted
            # rows have large negative prices. Preserve the original basis.
            p=p+opt.inflate*cone.ones
            y=y+opt.inflate*.0005*cone.ones
            s=s+opt.inflate*.012/(.5+x)
        initial=Point(x,p,s,y)
        print('new rows',len(price),'violations',sum(price<0),'worst',min(price),'initial mu',mu,
              'inserted mass',x[~ids].sum(),flush=True)
    if opt.resume:
        with np.load(scratch/(opt.resume+'-state.npz'),allow_pickle=False) as a:
            start=int(a['k'])
            initial=Point(a['x'],a['p'],a['s'],a['y'])
            best=float(a['best'])
    def callback(k,z,v):
        nonlocal best
        if hasattr(A,'stats') and A.stats:
            print('  Hessian/update/Cholesky seconds',*[round(v,3) for v in A.stats[-1]])
        if z.x[0]>best and cone.min(v+opt.shift*cone.ones)>0 and z.x.min()>=0:
            best=z.x[0]
            save(scratch/(opt.name+'-best.npz'),xs,z.x,k=k)
        tmp=scratch/(opt.name+'-tmp.npz')
        np.savez(tmp,k=k,x=z.x,p=z.p,s=z.s,y=z.y,best=best,F=basis_to_orig(K,L,z.y))
        write_checkpoint(tmp,scratch/(opt.name+'-state.npz'))
        if (scratch/(opt.name+'.stop')).exists():
            print('checkpoint stop');return True
        return best>opt.target
    z=solve(A,cone,e,c,w*opt.scale,mu0=opt.mu,pshift=opt.pshift,reg=opt.reg,refine=opt.refine,
        steps=opt.steps,frac=opt.frac,tol=opt.tol,callback=callback,initial=initial,
        start=start,corrector=opt.correction,method=method,adaptive=getattr(opt,'adaptive',False))
    print('best feasible (numerical)',best,'final primal',z.x[0],'dual',z.y[0],'cut multiplier',z.y[-1]/opt.cut if opt.cut else 0.)
    return z

def parser():
    p=argparse.ArgumentParser()
    for k,t in [('d1',int),('d2',int),('name',str)]:p.add_argument(k,type=t)
    for k,d in dict(data='small',edge=-1,cut=100.,whiten='base',shift=1e-6,mu=.0001,pshift=.1,reg=2e-14,refine=1,steps=100,frac=.98,tol=1e-6,correction=1.,scale=1.,target=1e3,resume='',chunk=6144).items():p.add_argument('--'+k,type=type(d),default=d)
    p.add_argument('--gpu',action='store_true')
    p.add_argument('--adaptive',action='store_true')
    p.add_argument('--hybrid',action='store_true')
    p.add_argument('--tensor',type=int,default=0)
    p.add_argument('--buckets',action='store_true')
    p.add_argument('--energy',type=int,default=0)
    p.add_argument('--harmonic',type=int,default=0)
    p.add_argument('--maxek',type=int,default=10)
    p.add_argument('--introduce',default='')
    p.add_argument('--inflate',type=float,default=0.)
    p.add_argument('--mass',type=float,default=.004)
    p.add_argument('--slack',type=float,default=1.e-5)
    p.add_argument('--cross',type=float,default=.5)
    p.add_argument('--packed',action='store_true')
    p.add_argument('--slim',type=int,default=0)
    p.add_argument('--vram',type=float,default=5.25)
    p.add_argument('--panel',type=int,default=512)
    return p
if __name__=='__main__':run(parser().parse_args())
