"""Numerical fixed-cardinality four-site problem with a common set of size-four weights.
Rows include every lower face with its exact cardinality multiplier.
A positive margin only becomes a proof after separate exact validation.
"""
import argparse, copy
from fixed import *
from ipm import Point,Equations
from model import Block,ThreadPoolExecutor,combinations_with_replacement
from localize import legs,weight
from multiplier import types

def restricted(K):
    R=copy.copy(K)
    blocks,ix=reducer(K)
    R.blocks=blocks
    R.n=len(ix)
    R.ent=K.ent[K.eo[8]:].copy()
    assert np.all(R.ent['0']==ix)
    R.ent['0']=np.arange(len(ix),dtype=np.int32)
    R.eo=np.array([0]*9+[R.n],np.int32)
    R.grp={k:G[(G[:,4]==2)&(G[:,5]==2)].copy() for k,G in K.grp.items()}
    assert list(map(len,R.grp.values()))==[0,1,3,3]
    return R

def wrangle(k,X):
    # Remap lower-dimensional edge pairs to the packed 4x4 indices.
    sites=list(combinations(range(4),k))
    lines=[]
    for subset in sites:
        for u,v in combinations_with_replacement(list(combinations(subset,2)),2):
            if len(set(u+v))==k:lines.append((*u,*v,2,2))
    return np.array(lines,dtype=np.int32)

def reduced_groups(R,N):
    # Three copies of the same pair-pair kernel table multiplied by
    # the respective marginal coefficients at sizes 2,3,4.
    mats=[]
    groups=[]
    for k in [2,3,4]:
        dat=R.ent.copy()
        dat['f']/=math.comb(N-k,4-k)
        mats.append(dat)
        g=wrangle(k,None)
        # Kernel Rust backend uses the length field for the segment ID
        # and tests the two fields for equality for diagonal segments.
        # Use only nonempty IDs. Segment 4 for diagonal pairs, 5 for
        # pairs with one common element and 8 for disjoint pairs.
        g[:,4:]=[(1,1),(1,2),(2,2)][k-2]
        groups.append(g)
    T=copy.copy(R)
    T.grp={4:np.vstack(groups)}
    T.ent=np.concatenate(mats)
    ends=np.zeros(9,np.int32);ends[[4,5,8]]=R.n
    T.eo=np.array([0]+list(np.cumsum(ends)),np.int32)
    return T

def induced_edges(X,N,d,start,v):
    """All edge-square multipliers via integration over the six marked edges."""
    extras=[];bl=[];meta=[]
    if d<0:return np.empty((len(X),0)),bl,meta
    xs=[None]*3+[X]
    for kind,k in types(d):
        if k<0:continue
        b=Block(('edge',kind),list(range(k+1)),start)
        H=np.zeros((len(X),b.size));D=H.copy()
        for t,U,_ in legs(xs,4):
            y,z=(u-w for u,w in U)
            P=chebvander((4*t+1)/3,k)
            B=P[:,b.i]*P[:,b.j]*b.scale
            B*=np.broadcast_to(weight(t,kind),len(t))[:,None]
            D+=B*((y*y+z*z)/(N-3))[:,None]
            H+=B*(2*y*z)[:,None]
        x=np.r_[np.zeros(start),v@D]
        L=np.linalg.inv(np.linalg.cholesky(b.mat(x)+1.e-7*np.eye(k+1)))
        extras.append((H+D)@transform_matrix(b,L).T)
        meta.append((kind,L))
        bl.append(b)
        start=b.end
    return np.column_stack(extras),bl,meta

class SideColumns:
    """Keep the sparse families separate until a panel reaches the solver."""
    def __init__(self,M):
        self.shape=(M.shape[0],0)
        self.parts=[]
        self.add(M)
    def add(self,A,sparse=False):
        if sparse:
            from scipy.sparse import csr_matrix
            A=csr_matrix(A)
        self.parts.append(A)
        if A.shape[0]!=self.shape[0]:raise ValueError('side heights')
        self.shape=(self.shape[0],self.shape[1]+A.shape[1])
    def put(self,sl,H):
        start=0
        for A in self.parts:
            W=A[sl]
            H[:,start:start+A.shape[1]]=W if isinstance(W,np.ndarray) else W.toarray()
            start+=A.shape[1]
        assert start==H.shape[1]

def assemble(opt):
    xs,w=load(BASE/'scratch'/(opt.data+'.npz'))
    N=opt.N;tot=math.comb(N,4)
    K=Kernel(opt.d1,opt.d2,getattr(opt,'radials',0))
    X=xs[3]
    if opt.cap and opt.cap<len(X):
        z=w[-len(X):];id=np.argsort(-z)[:opt.cap]
        X=X[id];v=z[id]
    else:v=w[-len(X):]
    v=v*(tot/v.sum())
    L=pairbasis(K,equilibrate(K,xs,w,N=N))
    R=restricted(K)
    U=reduced_groups(R,N)
    if opt.root>=0:
        from rootblocks import root_blocks
        extra,B,meta=root_blocks(X,N,opt.root,R.n,v)
    else:
        extra,B,meta=induced_edges(X,N,opt.edge,R.n,v)
    extra=SideColumns(extra)
    if getattr(opt,'harmonic',0):
        from harmonic import blocks as harmonic_blocks,dummy
        Z,W,m1=harmonic_blocks(dummy(X),v,N,opt.harmonic,R.n+extra.shape[1],opt.maxek)
        extra.add(Z)
        B+=W;meta+=m1
        del Z
    if getattr(opt,'energy',0):
        from energy import blocks as energy_blocks,dummy
        Z,W,m1=energy_blocks(dummy(X),v,N,opt.energy,R.n+extra.shape[1],opt.maxek)
        extra.add(Z)
        B+=W;meta+=m1
        del Z
    if getattr(opt,'caps',0):
        from cap import blocks as cap_blocks
        Z,W,m1=cap_blocks(X,N,opt.caps,R.n+extra.shape[1],v,list(map(int,opt.caplist.split(','))))
        for b in W:
            j=b.pos-R.n-extra.shape[1]
            h=v@Z[:,j:j+b.size]
            a=np.zeros((b.dim,b.dim))
            a[b.i,b.j]=a[b.j,b.i]=h/b.scale
            print('cap',b.lam,'initial min',np.linalg.eigvalsh(a)[0],flush=True)
        extra.add(Z)
        B+=W;meta+=m1
        del Z
    if getattr(opt,'slices',0):
        from slices import make
        if opt.buckets:raise ValueError("slices include the scalar buckets")
        Z,W,m1=make(X,N,v,opt.slices,R.n+extra.shape[1])
        extra.add(Z,True)
        B+=W;meta+=m1
        del Z
    if getattr(opt,'flags',''):
        import flags
        for filename in opt.flags.split(','):
            Z,W,m1=flags.make(X,N,v,filename,R.n+extra.shape[1])
            extra.add(Z)
            B+=W;meta+=list(m1.items())
            del Z
    if getattr(opt,'links',''):
        import links
        for spec in opt.links.split(','):
            label,d=spec.split(':')
            Z,W,m1=links.make(X,N,v,label,int(d),R.n+extra.shape[1])
            extra.add(Z)
            B+=W;meta+=m1
            del Z
    if getattr(opt,'buckets',False):
        from grid import columns
        bucket,t=columns([np.empty((0,0)),np.empty((0,1)),np.empty((0,3)),X],v,N)
        extra.add(bucket,True)
        del bucket
    if getattr(opt,'integer',''):
        from integercuts import columns
        counts=columns(X,N,opt.integer,tot)
        print('integer cuts',counts.shape[1],'initial minimum',min(v@counts),flush=True)
        extra.add(counts)
    if getattr(opt,'lens',''):
        from lens import columns
        for path in opt.lens.split(','):
            pairs=columns(X,v,N,path,tot)
            extra.add(pairs)
            del pairs
    if getattr(opt,'opposite',False):
        import opposite
        Z,_,_,_=opposite.make(X,N,v,tot)
        extra.add(Z,True)
        del Z
    if getattr(opt,'triples',''):
        import tristar
        Z,_,_=tristar.make(X,N,v,tot,opt.triples)
        extra.add(Z,True)
        del Z
    pad=0
    if getattr(opt,'profiles',''):
        from profiles import prep,LEVELS
        levels=LEVELS if opt.profiles=='default' else list(map(int,opt.profiles.split(',')))
        H,P,zscale,Zq=prep(X,v,N,levels,tot)
        pad=len(P)
        extra.add(H)
        opt.star=(levels,Zq,zscale)
        del H
    cone=Cone(R.blocks+B,R.n+extra.shape[1]+1)
    # max t + bias * sum(x)/tot  subject to
    #    eI - tI + R'x >= 0, sum(x)/tot <=1.
    e=opt.offset*cone.ones
    e[-1]=1.
    r=-cone.ones.copy()
    r[-1]=0.
    c=np.r_[1.,np.full(len(X),opt.bias/tot),np.zeros(pad)]
    vstart=v
    if np.any(v<=0.):
        # Keep calibration fixed but start new primal entries inside.
        vstart=np.maximum(v,0.004)
        vstart*=tot/vstart.sum()
    start=np.r_[opt.offset,vstart*.98,np.full(pad,.08)]
    n=len(r)
    if opt.gpu:
        if getattr(opt,'packed',False):
            from packed import PackedRows
            out=PackedRows((len(X)+1+pad,n),chunk=opt.chunk,max_gb=opt.vram,block=opt.panel,digits=opt.tensor or 7,slim=opt.slim)
        elif getattr(opt,'tensor',0):
            from tensorrows import TensorRows
            out=TensorRows((len(X)+1+pad,n),chunk=opt.chunk,max_gb=opt.vram,block=512,digits=opt.tensor)
        else:
            from gpuip import SplitRows
            out=SplitRows((len(X)+1+pad,n),chunk=opt.chunk,max_gb=opt.vram,block=512)
    else:out=np.empty((len(X)+1+pad,n))
    def put(sl,A):
        if opt.gpu:out.put(sl,A)
        else:out[sl]=A
    put(slice(0,1),r[None,:])
    speed=getattr(out,'fast_basis',False)
    if speed:
        from premult import Congruence
        C=Congruence(R,L,out)
    else:TT=[transform_matrix(b,l).T.copy() for b,l in zip(R.blocks,L)]
    count=0
    for k,sl,Y in U.panels([[],[],[],X],threads=opt.threads,chunk=opt.batch):
        data=np.empty((len(Y),n))
        if speed:C(Y,data)
        else:
            for b,t in zip(R.blocks,TT):data[:,b.sl]=Y[:,b.sl]@t
        extra.put(sl,data[:,R.n:-1])
        data[:,-1]=-1./tot
        put(slice(sl.start+1,sl.stop+1),data)
        count+=len(Y)
        if count%5000<len(Y):print('rows',count,flush=True)
    if pad:
        for i in range(0,pad,opt.batch):
            j=min(pad,i+opt.batch)
            data=np.zeros((j-i,n))
            data[:,-1-P.shape[1]:-1]=P[i:j]
            put(slice(len(X)+1+i,len(X)+1+j),data)
    A=out if opt.gpu else Rows(out)
    return X,A,cone,e,c,start,R,L,meta

def run(opt):
    t=time.monotonic()
    print(opt,flush=True)
    X,A,cone,e,c,x0,K,L,meta=assemble(opt)
    print('built',A.m,A.n,cone.dim,'elapsed',time.monotonic()-t)
    method=Equations
    if opt.gpu:
        if opt.packed:
            from packed import PackedSystem
            method=PackedSystem
        else:
            from gpuip import DeviceSystem
            method=DeviceSystem
    tmp=BASE/'scratch'
    tot=math.comb(opt.N,4)
    init=None;start=0;best=0.
    if opt.resume:
        with np.load(tmp/(opt.resume+'-state.npz')) as u:
            start=int(u['k']);best=float(u['best'])
            init=Point(u['x'],u['p'],u['s'],u['y'])
    def cb(k,z,v):
        nonlocal best
        if opt.gpu and A.stats:
            print('  timings',*[round(x,2) for x in A.stats[-1]],flush=True)
        m=z.x[1:1+len(X)].sum()/tot
        d=v+(z.x[0]-opt.offset)*cone.ones;d[-1]=1e3
        merit=cone.min(d)/m
        print('  mass',m,'normalized min eig',merit,'objective gap to test',c@z.x-(opt.offset+opt.bias))
        if merit>best:
            best=merit
            stars={}
            if getattr(opt,'profiles',''):
                levels,Zq,zscale=opt.star
                stars=dict(levels=np.array(levels),patterns=np.array([(*p,*([-1]*(5-len(p)))) for p in Zq],dtype=np.int32).reshape((-1,5)),
                           profile_weights=z.x[1+len(X):]*zscale*tot/m)
            np.savez(tmp/(opt.name+'-best.npz'),x4=X,w=z.x[1:1+len(X)]/m,k=k,N=opt.N,**stars)
        np.savez(tmp/(opt.name+'-state.npz'),k=k,best=best,x=z.x,p=z.p,s=z.s,y=z.y)
        return best>opt.target or (tmp/(opt.name+'.stop')).exists()
    return solve(A,cone,e,c,x0,mu0=opt.mu,pshift=opt.regp,reg=opt.reg,refine=opt.refine,
                 steps=opt.steps,tol=opt.tol,frac=opt.frac,callback=cb,method=method,start=start,initial=init,
                 adaptive=getattr(opt,'adaptive',False))
def parser():
    p=argparse.ArgumentParser()
    for k,t in [('d1',int),('d2',int),('name',str)]:p.add_argument(k,type=t)
    for k,d in dict(N=43,data='k1420-best',edge=7,root=-1,mu=1.e-6,regp=.005,reg=5.e-14,refine=2,steps=80,
                    offset=.01,bias=.02,target=3.e-6,chunk=3072,vram=5.,batch=250,threads=3,
                    tol=1e-10,frac=.98,cap=0,resume='').items():p.add_argument('--'+k,type=type(d),default=d)
    p.add_argument('--integer',default='')
    p.add_argument('--lens',default='')
    p.add_argument('--flags',default='')
    p.add_argument('--links',default='')
    p.add_argument('--opposite',action='store_true')
    p.add_argument('--triples',default='')
    p.add_argument('--tensor',type=int,default=0)
    p.add_argument('--buckets',action='store_true')
    p.add_argument('--radials',type=int,default=0)
    p.add_argument('--slices',type=int,default=0)
    p.add_argument('--profiles',default='')
    p.add_argument('--caps',type=int,default=0)
    p.add_argument('--caplist',default='199')
    p.add_argument('--energy',type=int,default=0)
    p.add_argument('--harmonic',type=int,default=0)
    p.add_argument('--maxek',type=int,default=10)
    p.add_argument('--packed',action='store_true')
    p.add_argument('--panel',type=int,default=768)
    p.add_argument('--slim',type=int,default=0)
    p.add_argument('--gpu',action='store_true')
    p.add_argument('--adaptive',action='store_true')
    return p

if __name__=='__main__':run(parser().parse_args())
