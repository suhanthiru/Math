"""Search for off-sample violations of the fixed-size dual.
Only diagnostics or row generation; no continuum certificate.
"""
from conditional import *
from separate import Dual,diverse,improve,random
from fixedgrad import eval_all
from harmonicgrad import all_harmonics
from rootblocks import root_blocks
from integercuts import columns
from dataclasses import dataclass
from numpy.polynomial import Chebyshev,Polynomial
from differential import edge_gradient

def induced_poly(X,h,N):
    v,g=edge_gradient(4,X,h)
    for p in subs(3):
        a,b=edge_gradient(3,X[:,p],h)
        v+=a/(N-3)
        g[:,p]+=b/(N-3)
    return v,g

class FixedDual:
    def __init__(self,opt):
        self.opt=opt
        if opt.buckets or opt.energy:raise ValueError('bucket or energy dual present')
        N=self.N=opt.N
        a=BASE/'scratch'
        xs,w=load(a/(opt.data+'.npz'))
        X=xs[-1]
        v=w[-len(X):]
        if opt.cap and opt.cap<len(X):
            id=np.argsort(-v)[:opt.cap];X=X[id];v=v[id]
        self.tot=tot=math.comb(N,4)
        v=v*tot/v.sum()
        self.X=X
        with np.load(a/(opt.name+'-state.npz')) as z:
            self.x=z['x'];self.y=Y=z['y'];self.p=z['p'];self.s=z['s']
            print('checkpoint',int(z['k']),'best margin',float(z['best']))
        K=Kernel(opt.d1,opt.d2)
        L=pairbasis(K,equilibrate(K,xs,w,N=N))
        R=restricted(K)
        U=reduced_groups(R,N)
        F=basis_to_orig(R,L,Y)
        self.F=F[:U.n]
        self.U=U
        self.Z=Dual(U,self.F)
        self.coeffs=[]
        self.h=None
        if opt.root>=0:
            A,B,meta=root_blocks(X,N,opt.root,R.n,v)
            self.coeffs=[(spec,M.T@b.mat(Y)@M) for b,(spec,M) in zip(B,meta)]
        else:
            A,B,meta=induced_edges(X,N,opt.edge,R.n,v)
            h=Polynomial([0.]);t=Polynomial([0.,1.])
            for b,(kind,L) in zip(B,meta):
                M=L.T@b.mat(Y)@L
                base=[Chebyshev.basis(i,domain=[-1,.5]).convert(kind=Polynomial) for i in range(b.dim)]
                p=Polynomial([0.])
                for i,u in enumerate(base):
                    for j,q in enumerate(base):
                        p+=M[i,j]*u*q
                if kind&1:p*=1+t
                if kind&2:p*=1-2*t
                h+=p
            self.h=h
        n=R.n+A.shape[1]
        self.harm=[]
        if opt.harmonic:
            from harmonic import blocks,dummy
            Z,B1,meta1=blocks(dummy(X),v,N,opt.harmonic,n,opt.maxek)
            self.harm=[(spec,M.T@b.mat(Y)@M) for b,(spec,M) in zip(B1,meta1)]
            B+=B1
            A=np.column_stack([A,Z]);n+=Z.shape[1]
            del Z
        self.tail=Y[n:-1]
        self.in_sample=A@Y[R.n:n]
        self.rhs=Y[-1]-opt.bias
        print('mass-adjusted dual threshold',self.rhs,'joint objective minus test',self.rhs+opt.offset*(Y[:-1]@Cone(R.blocks+B,len(Y)).ones[:-1]-1))
        print('traces kernel',Y[:R.n]@Cone(R.blocks,R.n).ones,
              'roots',sum(b.mat(Y).trace() for b in B),'counts',sum(self.tail),'max',max(self.tail,default=0.))
        self.unscaled=bool(opt.integer)
    def count(self,X):
        if self.opt.integer and self.unscaled:
            return columns(X,self.N,self.opt.integer,self.tot)@self.tail
        return np.zeros(len(X))
    def eval(self,k,X,threads=2):
        assert k==4
        v,g=self.Z.eval(4,X,threads)
        if self.h is not None:u,f=induced_poly(X,self.h,self.N)
        else:u,f=eval_all(X,self.N,self.coeffs)
        if self.harm:
            q,d=all_harmonics(X,self.N,self.harm)
            u+=q;f+=d
        return (u+v+self.count(X))*self.tot,(g+f)*self.tot
    def scores(self,X,threads=2,raw=False):
        out=np.empty(len(X))
        for _,sl,Y in self.U.panels([[],[],[],X],threads=threads,chunk=320):
            out[sl]=Y@self.F
            if not raw:
                out[sl]+=(induced_poly(X[sl],self.h,self.N) if self.h is not None else eval_all(X[sl],self.N,self.coeffs))[0]+self.count(X[sl])
                if self.harm:out[sl]+=all_harmonics(X[sl],self.N,self.harm)[0]
        return out*self.tot
    def check(self,ids):
        X=self.X[ids]
        a=self.scores(X,1,raw=True)
        scores=a+self.tot*(self.in_sample[ids]+self.count(X))
        v,g=self.eval(4,X)
        scale=max(1.,max(abs(a)))
        err=max(abs(v-scores))/scale
        print('in-sample reference discrepancy',err,'max scores',scores.max(),'slack agreement',max(abs(scores+self.s[1:][ids]*self.tot-self.rhs)))
        assert err<1e-6
def run(opt):
    start=time.monotonic()
    M=FixedDual(opt)
    ids=np.argsort(-M.x[1:])[:opt.count]
    M.check(ids[:65])
    pools=[random(4,opt.random,699137)]
    tmp=BASE/'scratch'
    for data in opt.pools.split(','):
        if not data:continue
        with np.load(tmp/(data+'.npz')) as a:pools.append(a['x4'])
    X=np.vstack(pools)
    v=M.scores(X,opt.threads)
    print('initial',len(X),'max',v.max(),'positive',sum(v>0.),'elapsed',time.monotonic()-start,flush=True)
    initial=np.vstack((M.X[ids],X[diverse(X,v,opt.count,3)]))
    Y,y=improve(M,4,initial,opt.moves,opt.threads)
    h=diverse(Y,y,opt.count,4)
    X=Y[h]
    v=M.scores(X,opt.threads)
    w=M.count(X)*M.tot
    print('best max',v.max(),'positive',sum(v>1.e-9),'pure polynomial max',max(v-w),'cost',w[v.argmax()])
    print('at',X[v.argmax()],'independent score error',max(abs(y[h]-v)),'elapsed',time.monotonic()-start)
    np.savez(tmp/(opt.name+'-out.npz'),x4=X,v4=v)
if __name__=='__main__':
    ap=parser()
    ap.add_argument('--moves',type=int,default=20)
    ap.add_argument('--random',type=int,default=3000)
    ap.add_argument('--count',type=int,default=128)
    ap.add_argument('--pools',default='')
    run(ap.parse_args())
