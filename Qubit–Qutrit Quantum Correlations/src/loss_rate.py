"""Estimate G_after_grouping / (a*loss_Z + b*loss_X).
The losses compare quantum information for one Pauli readout to the
matched information, using the same grouping. Binary64 stress test only.
"""
import argparse,json
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
from cqc import *
from search import logm_pos,likelihood
from coherence_relax import adj
H=np.array([[1.,1.],[1.,-1.]])/np.sqrt(2.)
U=np.stack([np.eye(6),np.kron(H,fourier(3))])
C=np.array([[1.,0.,0.],[0.,1.,1.]])
def pin(y):
    w=adj(U)@y@U
    s=w.reshape(2,2,3,2,3)
    return w,s[:,0,:,0,:],s[:,1,:,1,:]
def grade(y,lim):
    a,b=reduce(y)
    g=logm_pos(y)[0]-np.kron(logm_pos(a)[0],np.eye(3))-np.kron(I2,logm_pos(b)[0])
    u,p,q=pin(y)
    out=[]
    for k,V in enumerate(U):
        tab=u[k].diagonal().real.reshape(2,3)
        L=C if k<lim else np.eye(3)
        M=likelihood(tab@L.T)[0]@L
        d=np.diag(M.ravel())
        g-=V@d@adj(V)
        h=-d-np.kron(I2,logm_pos(p[k]+q[k])[0])
        for j,P in enumerate([p[k],q[k]]):
            h[3*j:3*j+3,3*j:3*j+3]+=logm_pos(P)[0]-np.log(P.trace().real.clip(1.e-30))*np.eye(3)
        out.append(V@h@adj(V))
    K=np.array([g,*out])
    return (y.conj()*K).sum((1,2)).real,K

def fun(v,lim,wt,reg,pressure=1.):
    W=unpack(v,6)
    y=gram(W)
    (g,z,x),M=grade(y,lim)
    den=wt[0]*z+wt[1]*x
    D=wt[0]*M[1]+wt[1]*M[2]
    if reg:
        val=(g+reg)/(den+reg/2)
        G=(M[0]-val*D)/(den+reg/2)
    else:
        val=g-pressure*den
        G=M[0]-pressure*D
    return val,pack(2*(G@W-W*np.vdot(G,y).real)/np.vdot(W,W).real)
def check():
    rng=np.random.default_rng(2321)
    for i in range(3):
        for j in range(3):
            x,d=rng.normal(size=(2,72))
            f=lambda u:fun(u,i,[.4,.6],.03125 if j else 0.)
            e=2e-6
            if abs((f(x+e*d)[0]-f(x-e*d)[0])/(2*e)-f(x)[1]@d)>5.e-7:
                raise ArithmeticError('finite difference')
    print("derivative checks passed",flush=True)

def run(job):
    lim,wt,k=job
    rng=np.random.default_rng(k)
    a,b=rng.uniform(.03,.46,2)
    h=bloch(a,0.,b)
    V=unit([0.,1.,-1.]);U0=ket(3);V0=fourier(3)[:,0]
    P=proj(V)
    ll=10.**rng.uniform(-2.,-.05)
    beta=(1.-ll)*P+ll*(np.eye(3)-P)/2
    if k%3==0:W=random_vec(rng,(6,6))
    else:
        M=np.kron(h,beta)
        s=l=.42*ll
        M+=.5*(s*np.kron(X,proj(V0)-P)+l*np.kron(Z,proj(U0)-P))
        t,m=np.linalg.eigh(M)
        W=m*np.sqrt(t.clip(.002))+random_vec(rng,(6,6))*rng.uniform(.001,.02)
    v=pack(W)
    data=[]
    for reg,pressure in [(0.,1.05),(2e-4,1.),(4.e-6,1.),(2.e-8,1.)]:
        o=minimize(fun,v,args=(lim,wt,reg,pressure),jac=True,method="L-BFGS-B",
                   options=dict(ftol=1.e-13,gtol=2.e-9,maxiter=160,maxls=30,maxcor=22))
        v=o.x
        y=gram(unpack(v,6))
        (g,m,n),_=grade(y,lim)
        a,b=reduce(y)
        data.append(dict(lim=lim,wt=wt,k=k,reg=reg,g=g,lz=m,lx=n,ratio=g/max(wt[0]*m+wt[1]*n,1.e-20),
              alpha=[np.vdot(j,a).real for j in [X,Y,Z]],beta=np.linalg.eigvalsh(b).tolist(),gap=info(y)['gap'],v=v.tolist()))
    return data
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',default=12,type=int)
    ps.add_argument('--workers',default=4,type=int)
    ps.add_argument('--out',default='results/loss-rate.jsonl')
    args=ps.parse_args()
    check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for lim,wt in [(1,[1.,0.]),(1,[0.,1.]),(1,[1.,1.]),(2,[1.,1.]),(0,[1.,1.])]:
            rows=[]
            for y in pool.map(run,[(lim,wt,k+32715) for k in range(args.starts)]):
                for r in y:
                    rows.append(r)
                    print(json.dumps(r),file=f,flush=True)
            b=min([r for r in rows if r['lz']*wt[0]+r['lx']*wt[1]>1.e-7],key=lambda r:r['ratio'])
            print({k:v for k,v in b.items() if k!='v'},flush=True)
