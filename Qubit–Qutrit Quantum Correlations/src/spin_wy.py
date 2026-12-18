"""Two-axis entropy production. Replace the two data processing losses
by the Wigner--Yanase contribution to the logarithmic Fisher metric.

A negative at weight pi/4 falsifies this sufficient comparison only.
Search over a normalized Hermitian root. All results are numerical.
"""
from cqc import *
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import argparse,json,time

def adj(a):return a.conj().swapaxes(-2,-1)
@lru_cache(None)
def axes(n,c):
    if c==0.: u=fourier(n)
    else:
        assert n==2
        a,b=np.sqrt((1+c)/2),np.sqrt((1-c)/2)
        u=np.array([[a,b],[b,-a]])
    return np.stack([np.eye(n),u]),np.stack([np.kron(X,np.eye(n)),np.kron(Z,np.eye(n))])

SPIN=np.array([I2,X,Y,Z])
@lru_cache(None)
def observables(n,c):
    U,_=axes(n,c)
    P=np.einsum('ijk,ilk->ikjl',U,U.conj())
    return np.einsum('aij,vklm->avkiljm',SPIN,P).reshape(4,2,n,2*n,2*n)

def td(s):
    s=np.minimum(s,1.-2.e-14)
    r=np.sqrt(s)
    L=np.divide(np.arctanh(r),r,out=1.+s/3+s*s/5,where=s>1.e-6)
    D=np.divide(1./(1.-s)-L,2*s,out=1./3+.4*s+3.*s*s/7,where=s>1.e-6)
    return L,D

def terms(v,lam):
    # v has dimensions 3,2,k. The measured sign is z followed by x.
    y=v[1]
    z=np.stack([v[2,0],v[0,1]])
    s=(v**2).sum(0)
    b=z*z+y*y
    T,K=td(s)
    L,J=td(z*z)
    a=np.sqrt(np.maximum(1.-s,1.e-14))
    G=T-2.*lam/(1.+a)
    D=K-lam/(a*(1.+a)**2)
    f=b*G-z*z*L
    df=2.*b*D*v
    df[1]+=2.*y*G
    q=2.*z*(G-L-z*z*J)
    df[2,0]+=q[0]
    df[0,1]+=q[1]
    return f,df

def val(v,n,c,lam,targets,detail=False):
    M=unpack(v,2*n)
    M=.5*(M+adj(M))
    h0=np.linalg.norm(M)
    S=M/h0
    rho=S@S
    U,ls=axes(n,c)
    A=observables(n,c)
    # traces
    W=np.einsum('atkij,ji->atk',A,rho).real
    p=W[0].clip(1.e-30)
    w=W[1:]/p
    m=W[1:].sum(axis=2,keepdims=True)
    f,df=terms(w,lam)
    fm,dm=terms(m,0.)
    L=4*S-2*(ls@S@ls).sum(0)
    value=np.sum(f*p)-fm.sum()+lam*np.vdot(S,L).real
    grad=np.concatenate([(f-(w*df).sum(0))[None],df-dm],axis=0)
    # normalized variance
    B=np.stack([w[2,0],w[0,1]])
    z,x=m[2,0,0],m[0,1,0]
    dev=B-np.array([[z],[x]])
    V=(dev**2*p).sum(1)
    scale=np.array([x*x,z*z])
    N=V@scale
    g=0.*grad
    g[0]=scale[:,None]*(dev*dev-2*B*dev)
    g[3,0]=2*(scale[0]*dev[0]+z*V[1])
    g[1,1]=2*(scale[1]*dev[1]+x*V[0])
    floor,bb,vmin=targets
    u=1./(N+max(floor*1.e-5,1.e-13)) if floor>0 else 1.
    out=value*u
    if floor>0:
        grad=u*(grad-out*g)
        if N<floor:
            cost=1.-N/floor
            out+=6.*cost**2
            grad-=12.*cost/floor*g
        for j,(r,i) in enumerate([(z,3),(x,1)]):
            if abs(r)<bb:
                cost=1.-abs(r)/bb
                out+=2.*cost**2
                grad[i,j]-=4.*cost/bb*(1. if r>=0 else -1.)
            if V[j]<vmin:
                cost=1.-V[j]/vmin
                out+=2.*cost**2
                t=-4.*cost/vmin
                grad[0,j]+=t*(dev[j]**2-2*B[j]*dev[j])
                grad[i,j]+=2*t*dev[j]
    if detail:
        e=terms(w,0.)[0]
        local=(e*p).sum()-fm.sum()
        loss=0. if lam==0 else (value-local)/lam
        s0,P=np.linalg.eigh(S)
        u0=(s0*s0).clip(1.e-30)
        msk=(u0[:,None]-u0)*(np.log(u0[:,None])-np.log(u0))*.25
        spin=((abs(adj(P)@ls@P)**2)*msk).sum()-fm.sum()-(B*B*td(B*B)[0]*p).sum()
        return dict(ratio=float(value/N) if N>0 else None,sufficient=float(value),exact=float(spin),local=float(local),loss=float(loss),
                N=float(N),v=V.tolist(),p=p.tolist(),biases=m[:,0,0].tolist(),cond=w.tolist(),
                spec=np.linalg.eigvalsh(S).tolist(),factor=save_matrix(S),
                **info(rho,bases=[(I2,U[0]),(fourier(2),U[1])]))
    D=np.einsum('avk,avkij->ij',grad,A)
    G=D@S+S@D+2.*lam*u*L
    return out,pack((G-np.vdot(G,S).real*S)/h0)

def check():
    from flow import calc
    rng=np.random.default_rng(3130)
    for n,c in [(2,-1/3),(3,0.),(4,0.)]:
        for j in range(8):
            a=random_vec(rng,(2*n,2*n))
            S=gram(a)+np.eye(2*n)/20
            x=pack(S)
            d=unit(rng.normal(size=x.shape))
            targets=(0.,0.,0.) if not j%2 else (.001,.1,.003)
            f=lambda v:val(v,n,c,np.pi/4,targets)
            v,g=f(x)
            h=2.e-6
            delta=(f(x+d*h)[0]-f(x-d*h)[0])/(2*h)
            if abs(delta-g@d)>2.e-6*(1+abs(g@d)):raise ArithmeticError((n,j,delta,g@d))
            r=val(x,n,c,np.pi/4,targets,True)
            if not -1.e-11<r['loss'] or not r['sufficient']<=r['exact']+1.e-10:raise ArithmeticError('bound')
            if c==0. and abs(r['exact']-2*calc(gram(S),'alice')[0])>1.e-10:raise ArithmeticError('spin')
    print('gradient, flow and WY controls passed',flush=True)

def initial(n,c,i):
    rng=np.random.default_rng(264369+i)
    A=random_vec(rng,(2*n,2*n))
    R=axes(n,c)[0][1]
    if i%5==0:
        return pack(gram(A))
    if n==4:
        W=unit([1.,0.,1.,0.]);T=unit([0.,1.,0.,-1.])
        s=np.kron(bloch(.2,0.,.61),proj(W))+np.kron(bloch(.61,0.,.2),proj(T))
    else:
        q=proj(ket(n));r=proj(R[:,0])
        V=np.linalg.qr(np.c_[ket(n),R[:,0]])[0];P=V@adj(V)
        w=np.eye(n)-P
        if i%5==1:B=P
        elif i%5==2:B=w+10**rng.uniform(-2.,0.)*P
        elif i%5==3:B=P+10**rng.uniform(-2.,0.)*w
        else:B=gram(A[:n,:n])
        B/=np.trace(B).real
        a,b=rng.uniform(.06,.5,size=2)
        d,e=rng.uniform(.02,.6,size=2)
        H=np.kron(X,r-np.eye(n)*.5)*d+np.kron(Z,q-np.eye(n)*.5)*e
        s=np.kron(bloch(a,0.,b),B)+np.kron(I2,B)@H
    l,U=np.linalg.eigh(.5*(s+adj(s)))
    return pack((U*np.sqrt(l.clip(.00001)))@adj(U)+rng.uniform(.0001,.03)*A)

def work(job):
    n,c,i,lam,steps=job
    targets=[(0,0,0),(3.e-6,.06,3.e-5),(.001,.2,.003),(.02,.3,.018),(.0001,.36,.00017),(.000002,.03,1.e-6)][i//5%6]
    o=minimize(val,initial(n,c,i),args=(n,c,lam,targets),jac=True,method='L-BFGS-B',
               options=dict(ftol=1.e-13,gtol=1.e-10,maxiter=steps,maxcor=32,maxls=35))
    rec=val(o.x,n,c,lam,targets,True)
    return dict(i=i,n=n,c=c,lam=lam,steps=steps,targets=targets,success=bool(o.success),objective=float(o.fun),**rec)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--starts',type=int,default=60)
    p.add_argument('--steps',type=int,default=460)
    p.add_argument('--lam',type=float,nargs='+',default=[np.pi/4])
    p.add_argument('--sizes',type=int,nargs='+',default=[3,4])
    p.add_argument('--out',default='results/spin-wy.jsonl')
    a=p.parse_args()
    check()
    with ProcessPoolExecutor(a.workers) as ex,open(a.out,'w') as fp:
        for n in a.sizes:
            for lam in a.lam:
                r=list(ex.map(work,[(n,-1/3 if n==2 else 0.,i,lam,a.steps)for i in range(a.starts)]))
                for row in r:print(json.dumps(row),file=fp,flush=True)
                sel=[z for z in r if z['N']>1.e-9]
                for key in ['sufficient','ratio','exact','gap']:
                    m=min(sel,key=lambda z:z[key])
                    print(n,lam,key,'negatives',sum(z[key]<-1.e-9 for z in sel),
                      {k:m[k]for k in ['i','sufficient','exact','ratio','local','loss','gap','N','biases']},flush=True)
