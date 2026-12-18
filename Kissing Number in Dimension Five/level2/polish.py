"""Recover a feasible finite table by adjusting totals and smooth weight profiles.
This is only a numerical search. The trusted checks operate on the exported table."""
import argparse, sys, time
from support import load,save,BASE
from multiplier import append_blocks
from condition import *
from scipy.optimize import linprog

def profiles(xs,w,kind):
    n=len(w); V=[]
    T=offsets(xs)
    for k in range(4):
        x=xs[k];sl=slice(T[k],T[k+1])
        def add(a):
            v=np.zeros(n);v[sl]=w[sl]*a;V.append(v)
        add(1.)
        if kind and k>0:
            for h in [np.max(x,axis=1),np.min(x,axis=1),np.mean(x,axis=1),np.mean(x*x,axis=1),
                      np.sum(x==.5,axis=1)/len(x[0]), np.log(w[sl]+.0001)]:
                h=h-(w[sl]@h)/w[sl].sum()
                if abs(h).max()>1.e-10:add(h/abs(h).max())
    return np.array(V)

def constraints(opt,K,xs,w):
    if not opt.buckets:return append_blocks(K,xs,w,opt.degree)[:2]
    from grid import columns
    A,t=columns(xs,w)
    return A,[Block(('bucket',float(x)),[0],K.n+i) for i,x in enumerate(t)]

def prepare(opt):
    tmp=BASE/'scratch'
    xs,w=load(tmp/(opt.data+'.npz'))
    with np.load(tmp/(opt.state+'-state.npz')) as f:
        z=f['x']; print('iteration',int(f['k']),'source value',z[0],flush=True)
    assert len(w)==len(z)
    # Add an optional smooth pair density, uniform in the Chebyshev angle.
    x2=-.25+.75*np.cos((np.arange(96)+.5)*np.pi/96)
    insert=len(xs[1])+1; tot=43*21
    c=np.r_[np.full(96,.2/96),.8*w[1:insert]/w[1:insert].sum()]*tot
    V=profiles(xs,z,opt.profiles)
    xs[1]=np.vstack([x2[:,None],xs[1]])
    ww=np.r_[z[:1],np.zeros(96),z[1:]]
    Ref=np.r_[w[:1],np.zeros(96),w[1:]]
    mass=np.r_[0.,c,np.zeros(len(ww)-len(c)-1)]
    U=np.vstack([np.column_stack((V[:,:1],np.zeros((len(V),96)),V[:,1:])),mass])
    K=Kernel(opt.d1,opt.d2)
    L=equilibrate(K,xs,Ref)
    B,blocks=constraints(opt,K,xs,Ref)
    A=np.zeros((len(U)+1,K.n+B.shape[1]))
    W=np.vstack([ww,U])
    A[0,0]=1
    tt=time.monotonic()
    for k,sl,M in K.panels(xs,threads=opt.threads,chunk=196):
        A[:,:K.n]+=W[:,sl]@M
        if sl.start//10000<sl.stop//10000 or sl.stop==len(ww):
            print('moment row',sl.stop,'of',len(ww),'time',round(time.monotonic()-tt,1),flush=True)
    A[:,K.n:]=W@B
    for v in A:v[:]=scaled_u(K,L,v)
    save(tmp/(opt.name+'-basis.npz'),xs,ww,U=U,A=A)
    return xs,ww,U,A,K.blocks+blocks

def recover(opt):
    fn=BASE/'scratch'/(opt.name+'-basis.npz')
    xs,w=load(fn)
    f=np.load(fn)
    K=Kernel(opt.d1,opt.d2)
    _,blocks=constraints(opt,K,xs,w)
    return xs,w,f['U'],f['A'],K.blocks+blocks

def run(opt):
    xs,w,U,A,blocks=(recover if opt.reuse else prepare)(opt)
    mats=[(b.lam,b.mat(A)) for b in blocks]
    vec=np.zeros(len(U));vec[0]=1
    box=np.ones(len(U))*opt.box
    bounds=[(-b,b) for b in box]
    bounds[-1]=(0,opt.box)
    # Raw coefficients are small changes relative to the original weights.
    # The linear cuts are PSD Rayleigh quotients with no sign tolerances in
    # the verification stage. Each LP is scaled for numerical accuracy.
    D=[np.r_[1.,np.zeros(len(U))]]
    planes=[]
    for it in range(opt.steps):
        a=D[-1]
        errors=[]
        for name,Y in mats:
            eig,H=np.linalg.eigh(np.einsum('i,ijk->jk',a,Y))
            errors.append((float(eig[0]),str(name)))
            J=H[:,eig < opt.floor*.91]
            if J.shape[1]:
                t=np.einsum('ij,kij->jk',J,Y@J)
                t[:,0]-=opt.floor
                planes.extend(t)
        low,lam=min(errors)
        score=w[0]*(1.+a[1])
        if it%5==0 or low>0:print(it,score,low,lam,len(planes),flush=True)
        if low>=opt.floor*.2:
            weights=w+a[1:]@U
            assert np.min(weights)>=0
            save(BASE/'scratch'/(opt.name+'.npz'),xs,weights)
            print('accepted',weights[0],low,lam,'min mass',float(weights.min()),'changes',a[1:].tolist())
            return
        P=np.array(planes)
        P*=np.minimum(1.e9,5000./np.max(abs(P),axis=1))[:,None]
        result=linprog(-vec,A_ub=-P[:,1:],b_ub=P[:,0],bounds=bounds,method='highs-ds',
                       options={'primal_feasibility_tolerance':1.e-9,'dual_feasibility_tolerance':1.e-9})
        if not result.success:raise ArithmeticError(result.message)
        D.append(np.r_[1.,result.x])
    raise ArithmeticError('did not reach margin')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for name,tp in [('d1',int),('d2',int),('data',str),('state',str),('name',str)]:ap.add_argument(name,type=tp)
    for name,val in dict(threads=3,degree=7,profiles=0,floor=2.e-8,box=.009,steps=150).items():
        ap.add_argument('--'+name,type=type(val),default=val)
    ap.add_argument('--buckets',action='store_true')
    ap.add_argument('--reuse',action='store_true')
    run(ap.parse_args())
