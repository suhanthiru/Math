"""Exploratory dual restriction for higher angular and radial degree.

Only selected rows of each PSD kernel block are used. Any dual extends by
congruence to the requested full basis. A moment table from this search
has to be tested on EVERY original row before it proves a barrier.
"""
from fit import *
from model import Block
from pathlib import Path

class Compression:
    def __init__(self,K,L,Q):
        self.K=K;self.L=L;self.Q=Q
        self.blocks=[];self.W=[];self.I=[];self.n=0
        for b,M,D in zip(K.blocks,L,Q):
            assert D.ndim==2 and D.shape[1]==b.dim and 0<D.shape[0]<=b.dim
            assert np.max(abs(D@D.T-np.eye(len(D))))<1.e-7
            b0=Block(b.lam,list(range(len(D))),self.n)
            self.blocks.append(b0)
            self.n=b0.end
            W=np.zeros_like(M)
            W[:len(D)]=D@M
            self.W.append(W)
            self.I.extend((b.pos+np.flatnonzero(b.j<len(D))).tolist())
        self.I=np.array(self.I,np.int32)
        assert len(self.I)==self.n and np.array_equal(Q[0],np.eye(K.blocks[0].dim))
    def map(self,X):
        out=np.empty((len(X),self.n))
        for b,p,W in zip(self.K.blocks,self.blocks,self.W):
            T=W[:p.dim]
            A=b.mat(X)
            out[:,p.sl]=p.vec(T@A@T.T)
        return out
    def lift(self,y):
        z=np.empty(self.K.n+len(y)-self.n)
        for b,p,D in zip(self.K.blocks,self.blocks,self.Q):
            z[b.sl]=b.vec(D.T@p.mat(y)@D)
        z[self.K.n:]=y[self.n:]
        return z
    def apply(self,Z):
        a=np.zeros(self.n)
        for b,p,D in zip(self.K.blocks,self.blocks,self.Q):
            a[p.sl]=p.vec(D@b.mat(Z)@D.T)
        return a

def orthogonal(A,candidates,d=1.e-7):
    if A.shape[1]:
        candidates=candidates-A@(A.T@candidates)
    if candidates.shape[1]:
        U,s,V=np.linalg.svd(candidates,full_matrices=False)
        U=U[:,s>d]
        return np.linalg.qr(np.column_stack([A,U]),mode='reduced')[0]
    return A

def restrict(K,L,old,F,reference=None,tol=.005,minrank=2,mode='full',neg=.00001):
    # F is represented on the original Chebyshev rows BEFORE conditioning.
    # The proposed T rows after preconditioning span the retained part of F.
    prior={b.lam:b for b in old.blocks}
    Q=[];lost=0.;tr=0.;diagnostic=0.;counts=0
    for b,l in zip(K.blocks,L):
        eye=np.eye(b.dim)
        p=prior.get(b.lam,None)
        if sum(b.lam)<=1:
            Q.append(eye);continue
        H=eye[:,:0]
        if p is not None:
            assert p.basis==b.basis[:p.dim] and p.dim<=b.dim
            # Lower triangular calibration means previous rows are still
            # represented using just the leading p.dim coordinates.
            T=np.linalg.inv(l[:p.dim,:p.dim])
            A=T.T@p.mat(F)@T
            vals,X=np.linalg.eigh(A)
            r=min(len(vals),max(minrank,int(np.sum(vals>max(0.,tol*vals[-1])))))
            H=eye[:,:p.dim]@X[:,-r:]
            lost+=sum(vals[:-r]);tr+=sum(vals)
        if mode=='full':
            H=np.column_stack([H,eye[:,p.dim if p else 0:]])
        elif mode=='angular' and p is not None:
            H=np.column_stack([H,eye[:,p.dim:]])
        elif mode=='radial' and not p:
            H=eye
        if reference is not None:
            R=b.mat(reference)
            w,T=np.linalg.eigh(R)
            V=T[:,w< -neg]
            if V.shape[1]:
                counts+=V.shape[1]
                H=orthogonal(H,V)
                diagnostic=min(diagnostic,w[0])
            if H.shape[1]==0:H=T[:,:1]
        if H.shape[1]==0:H=eye[:,:1]
        Q.append(np.ascontiguousarray(H.T))
    print('relative discarded trace',lost/max(1e-15,tr),'additional negative eigenspaces',counts,
          'worst min eigenvalue',diagnostic,flush=True)
    return Compression(K,L,Q)

def design(K,L,xs,w,opt):
    if opt.basis:
        f=np.load(BASE/'scratch'/(opt.basis+'-spaces.npz'))
        return Compression(K,L,[f['block%d'%i] for i in range(len(K.blocks))])
    p=Kernel(opt.a,opt.b)
    assert opt.a<=opt.d1 and opt.b<=opt.d2
    with np.load(BASE/'scratch'/(opt.fromstate+'-state.npz')) as f:
        F=f['F']
        R=None
        if opt.oracle:
            from oracle import extract
            R=scaled_u(K,L,extract(K,opt.oracle))
        if opt.reference:
            print('full moment oracle on',opt.reference,flush=True)
            data=load(BASE/'scratch'/(opt.reference+'.npz'))
            R=scaled_u(K,L,K.moment(*data,threads=opt.threads))
    return restrict(K,L,p,F,R,tol=opt.threshold,minrank=opt.minrank,
                    mode=opt.mode,neg=opt.neg)

def assemble(opt):
    from multiplier import append_blocks
    xs,w=load(BASE/'scratch'/(opt.data+'.npz'))
    K=Kernel(opt.d1,opt.d2)
    L=equilibrate(K,xs,w)
    M=design(K,L,xs,w,opt)
    print('block reduction',K.n,'to',M.n,'input rows',len(w),flush=True)
    if opt.dry:return
    extra,B,_=append_blocks(K,xs,w,opt.edge)
    blocks=M.blocks.copy();n=M.n
    for b in B:
        q=Block(b.lam,b.basis,n)
        blocks.append(q);n=q.end
    c=Cone(blocks,n)
    np.savez(BASE/'scratch'/(opt.name+'-spaces.npz'),**{'block%d'%i:Q for i,Q in enumerate(M.Q)})
    if opt.hybrid:
        from packed import PackedRows
        from premult import Congruence
        A=PackedRows((len(w),n),chunk=opt.chunk,max_gb=opt.vram,block=opt.panel,
                     digits=opt.tensor or 7,slim=opt.slim)
        U=Congruence(K,M.W,A)
    else:
        A=Rows(np.empty((len(w),n)))
    for k,sl,R in K.panels(xs,threads=opt.threads,chunk=opt.batch):
        T=np.empty((len(R),n))
        if opt.hybrid:
            U(R,R)
            T[:,:M.n]=R[:,M.I]
        else:T[:,:M.n]=M.map(R)
        T[:,M.n:]=extra[sl]
        if opt.hybrid:A.put(sl,T)
        else:A.A[sl]=T
        if sl.stop//5000>sl.start//5000:print('assembly',sl.stop,flush=True)
    return xs,w,K,L,M,A,c

def run_focus(opt):
    t=time.monotonic();tmp=BASE/'scratch'
    print('dual subspaces only',opt,flush=True)
    data=assemble(opt)
    if opt.dry:return
    xs,w,K,L,R,A,cone=data
    print('time',time.monotonic()-t,'reduced size',A.m,A.n,flush=True)
    method=Equations
    if opt.hybrid:
        from packed import PackedSystem
        method=PackedSystem
    e=-opt.shift*cone.ones.copy();e[0]+=1.
    c=np.zeros(len(w));c[0]=1.
    start=0;initial=None
    if opt.resume:
        assert opt.basis==opt.resume
        with np.load(tmp/(opt.resume+'-state.npz')) as a:
            initial=Point(a['x'],a['p'],a['s'],a['yc'])
            start=int(a['k'])
    def savepoint(k,z,v):
        if opt.hybrid and A.stats:print('warmup digits',A.digits,'seconds',*[round(a,2) for a in A.stats[-1]])
        y=R.lift(z.y)
        f=basis_to_orig(K,L,y)
        check=tmp/(opt.name+'-tmp.npz')
        np.savez(check,k=k,x=z.x,p=z.p,y=y,yc=z.y,s=z.s,F=f,reduced=R.n)
        write_checkpoint(check,tmp/(opt.name+'-state.npz'))
        if z.x[0]>opt.target and cone.min(v+opt.shift*cone.ones)>0:return True
        return (tmp/(opt.name+'.stop')).exists()
    x=np.maximum(w,opt.xmin)
    z=solve(A,cone,e,c,x*opt.scale,mu0=opt.mu,pshift=opt.pshift,
            reg=opt.reg,refine=opt.refine,steps=opt.steps,frac=opt.frac,
            tol=opt.tol,callback=savepoint,initial=initial,start=start,corrector=opt.correction,
            method=method,adaptive=opt.adaptive)
    print('subspace only. numerical result',z.x[0],z.y[0])

def test():
    # Check lifted svec coefficients, including the empty coordinate and
    # mixed singleton-pair entries, on random matrices and directly on atoms.
    from separate import Dual
    rng=np.random.default_rng(2132)
    a=Kernel(6,8);K=Kernel(8,12)
    xs,w=load(BASE/'scratch'/'small.npz')
    L=equilibrate(K,xs,w)
    F=rng.normal(size=a.n)
    for b in a.blocks:
        Y=b.mat(F)
        F[b.sl]=b.vec(Y@Y.T)
    moment=rng.normal(size=K.n)
    R=restrict(K,L,a,F,moment,tol=.25,mode='sparse')
    print('test dimensions',K.n,R.n,len(R.blocks))
    y=rng.normal(size=R.n)
    for b in R.blocks:
        Y=b.mat(y)
        y[b.sl]=b.vec(Y@Y.T)
    H=R.lift(y);f=basis_to_orig(K,L,H)
    assert f[0]==y[0]
    for b in K.blocks:
        A=b.mat(f)
        assert np.linalg.eigvalsh(A)[0]>-1.e-9*np.linalg.norm(A)
    for k in range(1,5):
        Y=K.rows(k,xs[k-1][:17])
        Z=R.map(Y)
        V=np.array([scaled_u(K,R.W,row) for row in Y])
        Z2=V[:,R.I]
        err=max(abs(Z-Z2).max(),abs(Y@f-Z@y).max())
        if err>1e-8:raise ArithmeticError(err)
    print('PASS restricted PSD lifts on all four domains')

if __name__=='__main__':
    if sys.argv[1]=='test':test();sys.exit()
    p=parser()
    p.set_defaults(edge=7,cut=0.,shift=1.e-7,pshift=.04,mu=.0001,refine=2)
    for k,d in dict(a=14,b=24,threshold=.001,minrank=2,neg=.005,basis='',fromstate='ex24q',
                    reference='',mode='full',threads=3,batch=164,xmin=.002).items():
        p.add_argument('--'+k,type=type(d),default=d)
    p.add_argument('--dry',action='store_true')
    p.add_argument('--oracle',default='')
    opt=p.parse_args()
    if opt.cut or opt.edge<0 or opt.energy or opt.buckets or opt.harmonic:raise ValueError('edge family only')
    run_focus(opt)
