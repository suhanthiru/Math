"""Schatten-2 trace inequality with opposite orderings averaged inside
the norm. Exploration, not a disproof search by itself. The objective is
compared to independent finite spectral sums and an unbounded control.
"""
from dual_rate import *
from poisson_split import initial
from pathlib import Path
import time
def dag(x):return x.conj().swapaxes(-2,-1)

@lru_cache(None)
def quad(m):
    if m==0:return np.array([.5+0j]),np.ones(1)
    t,w=np.polynomial.legendre.leggauss(m)
    t=15*t
    w*=15*np.pi/(2*(np.cosh(np.pi*t)+1))
    return (1.+1j*t)*.5,w/w.sum()

def split(x,n,c):
    k=n*n+2
    P=traceless(2)[0]
    R,T=traceless(n)
    A=np.einsum('a,aij->ij',x[:3],P)
    B=np.einsum('a,aij->ij',x[3:k],R)
    a,u,da=gibbs(A)
    b,v,db=gibbs(B)
    # eigenbases of the marginals independent of measurement bases
    l,V=np.linalg.eigh(A);g,W=np.linalg.eigh(B)
    S=np.kron(V,W)
    h=(l[:,None]+g-u-v).ravel()
    blocks=[];qq=[]
    for (Q,F,G),e in zip(choices(n,c),x[k:].reshape(2,n-1)):
        p=(adj(F)@b@F).diagonal().real
        q=(adj(Q)@a@Q)[0,0].real
        y,d=rows(q,p,e@T)
        blocks.append((Q,F,G,d))
        qq.append(y.ravel())
    def reverse(H,D,E):
        z1,z2=reduce(H)
        z1-=a*np.trace(H)
        z2-=b*np.trace(H)
        u1=np.zeros_like(a);u2=np.zeros_like(b)
        y=[]
        for (Q,F,G,d),v in zip(blocks,[D,E]):
            L,M,N=d(v.reshape(2,n))
            u1+=L*proj(Q[:,0])
            u2+=(F*M)@adj(F)
            y.extend(T@N)
        return np.r_[np.einsum('aij,ji->a',P,z1+da(u1)).real,np.einsum('aij,ji->a',R,z2+db(u2)).real,y]
    return h,S,qq[0],qq[1],blocks[1][2],reverse

def spectral(x,n,c):
    h,S,d,e,Q,rev=split(x,n,c)
    # u_i times lambda_a times v_j
    k=n*2
    w=(d[:,None,None]+h[None,:,None]+e[None,None,:]).ravel()*.5
    Y=((S[:,:,None]*(adj(S)@Q)[None,:,:])[:,:,:,None,None]
                  *np.eye(k)[:,None,None,:,None]*adj(Q)[None,None,:,None,:]).reshape(-1,k,k)
    M=w[:,None]-w
    C=np.exp(w[:,None]+w)*np.divide(M,np.sinh(M),out=np.ones_like(M),where=abs(M)>1.e-8)
    def val(T):
        Z=T.reshape(len(T),-1)
        return np.vdot(Z,C@Z).real-1.
    return val(.5*(Y+dag(Y))),val(Y),val(Y-dag(Y))+1

def trial(x,n,c=0.,m=260,weight=1.,detail=False,mode='avg'):
    h,S,d,e,Q,rev=split(x,n,c)
    z,t=quad(m)
    f=np.exp(z[:,None]*d)
    v=np.exp(z[:,None]*e)
    w=np.exp(z[:,None]*h)
    V=(Q*v[:,None,:])@adj(Q)
    W=(S*w[:,None,:])@adj(S)
    left=W@V;right=V@W
    A=f[:,:,None]*left
    B=right*f[:,None,:]
    M=.5*(A+B)
    N=.5*(A-B)
    rms=np.sum(abs(M)**2,axis=(1,2))
    ss=np.sum(abs(N)**2,axis=(1,2))
    p=t@rms
    r=t@ss
    if detail:
        b=chart(x,n,c,full=True)
        info0=info(b['rho'],bases=[(Q,F)for Q,F,_ in choices(n,c)])
        a=b['alpha']
        lam=np.exp(h)
        D=np.exp(d)-1.
        E=np.exp(e)-1.
        K=adj(S)@(Q*E)@adj(Q)@S
        J=adj(S)@(D[:,None]*S)
        gap=(h[:,None]-h)*.5
        T=np.sqrt(lam[:,None]*lam)*np.divide(gap,np.sinh(gap),where=abs(gap)>1.e-8,out=np.ones_like(gap))
        g=np.vdot(K,J*T).real
        return dict(value=float(p-1+(1.-weight)*r),sym=float(p-1),excess=float(g),
                    lost=float(r),mismatch=float(g-(p-1+r)),F=b['F'],
                    biases=[np.trace(a@v).real for v in [X,Y,Z]],**info0)
    # In ratio mode minimize the correction / positive bilinear term
    if mode=='avg':
        value=1-p-(1-weight)*r
        gp=-1.;gr=weight-1
    elif mode=='ratio':
        g=(p-1)+r
        floor=weight
        den=(g+np.hypot(g,floor))*.5
        value=(r+floor*5)/den
        gp=-value/np.hypot(g,floor)
        gr=gp+1./den
    else:raise ValueError(mode)
    U=t[:,None,None]*(gp*M+gr*N)
    L=t[:,None,None]*(gp*M-gr*N)
    gd=((U.conj()*A).sum(2)*z[:,None]+(L.conj()*B).sum(1)*z[:,None]).sum(0).real
    U=U*f.conj()[:,:,None];L=L*f.conj()[:,None,:]
    vg=dag(W)@U+L@dag(W)
    ge=(np.diagonal(adj(Q)@vg@Q,axis1=1,axis2=2).conj()*v*z[:,None]).sum(0).real
    wg=adj(S)@(U@dag(V)+dag(V)@L)@S
    dh=h[:,None]-h
    b=np.divide(w[:,:,None]-w[:,None,:],dh,
          out=.5*z[:,None,None]*(w[:,None,:]+w[:,:,None]),where=abs(dh)>1.e-7)
    T=S@(b.conj()*wg).sum(0)@adj(S)
    return value,rev(.5*(T+adj(T)),gd,ge)

def check():
    rng=np.random.default_rng(79651)
    gerr=qerr=0.
    for n,c in [(2,-1/3),(3,0.),(4,0.)]:
        for j in range(2):
            x,d=rng.normal(size=(2,n*n+2*n))
            for mode,wt in [('avg',1.),('avg',1.6),('ratio',.005)]:
                f=lambda x:trial(x,n,c,m=350,weight=wt,mode=mode)
                h=5.e-6
                du=f(x)[1]@d
                r=(f(x+h*d)[0]-f(x-h*d)[0])/(2*h)
                gerr=max(gerr,abs(r-du)/(1+abs(du)))
                if gerr>8.e-7:raise ArithmeticError(('gradient',n,du,r,gerr))
            s,e,k=spectral(x,n,c)
            rec=trial(x,n,c,m=450,detail=True)
            qerr=max(qerr,abs(s-rec['sym']),abs(e-rec['excess']),abs(k/4-rec['lost']))
            if qerr>3.e-11 or s<np.expm1(rec['F'])-1.e-11:raise ArithmeticError(('spectral',n,qerr,s,e,k,rec))
    print('gradient, spectral',gerr,qerr,flush=True)

def solve(job):
    i,n,c,m,steps,mode=job
    k=n*n+2
    x=initial(n,c,i+63887)
    bounds=[(-3.,3.)]*3+[(-7.,7.)]*(k-3)+[(-6.,6.)]*(2*n-2)
    stages=[('avg',1.)] if mode=='avg' else [('avg',.2),('ratio',.00002),('ratio',.0000002)]
    for rule,wt in stages:
        ans=minimize(trial,x,args=(n,c,m,wt,False,rule),jac=True,method='L-BFGS-B',
            bounds=bounds,options=dict(maxiter=steps,gtol=1.e-9,ftol=2.e-14,maxcor=26,maxls=32))
        x=ans.x
    r=trial(x,n,c,max(2*m,480),detail=True)
    a,e,h=spectral(x,n,c)
    if abs(a-r['sym'])>2.e-9:raise ArithmeticError(('accuracy',a,r))
    return dict(i=i,n=n,c=c,m=m,steps=steps,mode=mode,u=x.tolist(),
             ratio=float(h/(4*e))if e>1.e-10 else None,spectral=float(a),**r)

if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--quad',type=int,default=240)
    pa.add_argument('--starts',type=int,default=24)
    pa.add_argument('--steps',type=int,default=240)
    pa.add_argument('--sizes',type=int,nargs='+',default=[3,2,4])
    pa.add_argument('--modes',nargs='+',default=['avg','ratio'])
    pa.add_argument('--out',default='results/sym-gt.jsonl')
    a=pa.parse_args()
    check()
    with Path(a.out).open('w') as f:
        for n in a.sizes:
            for mode in a.modes:
                d=[]
                for i in range(a.starts):
                    r=solve((i,n,-1/3 if n==2 else 0.,a.quad,a.steps,mode))
                    print(json.dumps(r),file=f,flush=True)
                    d.append(r)
                best=max(d,key=lambda r:r['sym'])if mode=='avg'else min(d,key=lambda r:r['ratio']if r['ratio'] else 1.e9)
                print(n,mode,len(d),sum(r['sym']>1.e-8 for r in d),{k:v for k,v in best.items()if k!='u'},flush=True)
