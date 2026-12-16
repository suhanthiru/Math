"""Rare-outcome limit with a common blind ray w on the qutrit.
Keep both conditional likelihoods on the plane span(q,r).
Positive excess would disprove CQC on embedding at small weight.
"""
from cqc import *
from scipy.optimize import minimize
import argparse,json
from concurrent.futures import ProcessPoolExecutor
from scipy.special import logsumexp
from flow import entropy_slope
from functools import lru_cache

@lru_cache(None)
def settings(c):
    q=np.array([1.,0.]);r=np.array([np.sqrt(c),np.sqrt(1.-c)])
    return [(Z,q),(X,r)]
def logp(w):return np.log(w.clip(1.e-20))
def primal(y,a,c):
    m,n=reduce(y)
    sy,gy,_=entropy_slope(y,y)
    sb,gb,_=entropy_slope(n,n)
    _,ga,da=entropy_slope(a,m)
    # output excess S(y)-S(beta)+tr m log a+sum p_z D_z.
    d=ga
    val=-sy+sb+np.trace(m@ga).real
    grad=np.kron(ga,I2)+np.kron(I2,gb)-gy
    g=da
    probabilities=[]
    for (P,e),W in zip(settings(c),[I2,fourier(2).real]):
        V=np.kron(W,e[:,None])
        p=(V.conj().T@y@V).diagonal().real
        q=(W.conj().T@a@W).diagonal().real
        score=logp(p)-logp(p.sum()*q)
        val+=p@score;grad+=(V*score)@V.T
        g-=(W*(p/q.clip(1.e-16)))@W.T
        probabilities.append((p.tolist(),q.tolist()))
    return float(val),grad,g,probabilities
def pgrad(v,c):
    w=unpack(v[:-8],4);a=unpack(v[-8:],2)
    z,dy,da,_=primal(gram(w),gram(a),c)
    def grad(w,G):
        u=np.vdot(w,w).real
        g=G@w
        return -2/u*pack(g-w*np.vdot(w,g).real/u)
    return -z,np.r_[grad(w,dy),grad(a,da)]
paulis=np.array([X,Y,Z])
def state(u):
    r=max(np.linalg.norm(u),1.e-12)
    return (I2+np.einsum('i,ijk->jk',u*(np.tanh(r)/r),paulis))/2
def lognorm(a):return np.logaddexp(a,-a)
def model(v,c,full=False):
    t=v[:3];u=v[3:6];f=v[6:]
    r=np.linalg.norm(t);h=np.linalg.norm(u)
    a=state(t);b=state(u)
    H=(np.kron(np.einsum('i,ijk->jk',t,paulis),I2)+np.kron(I2,np.einsum('i,ijk->jk',u,paulis))
       -(lognorm(r)+lognorm(h))*np.eye(4))
    fields=[]
    # score f P - log E_alpha exp(fP)
    for w,(P,e) in zip(f,settings(c)):
        m=np.vdot(a,P).real
        l=np.arctanh(np.clip(m,-1.+2.e-15,1.-2.e-15))
        s=lognorm(l+w)-lognorm(l)
        H+=np.kron(w*P-s*I2,proj(e))
        fields.append(s)
    p,V=np.linalg.eigh(H)
    q=logsumexp(p)
    G=(V*np.exp(p-q))@V.conj().T
    if full:return q,G,a,b
    A,B=reduce(G)
    grad=np.r_[np.einsum('ijk,kj->i',paulis,A-a).real,np.einsum('ijk,kj->i',paulis,B-b).real,0.,0.]
    if r>1.e-8:
        U=t/r
        K=(np.tanh(r)/r)*(np.eye(3)-np.outer(U,U))+(1-np.tanh(r)**2)*np.outer(U,U)
    else:K=np.eye(3)
    for j,(w,s,(P,e)) in enumerate(zip(f,fields,settings(c))):
        mass=np.vdot(e,B@e).real
        lm=np.vdot(a,P).real
        # d log E exp(wP)/d lm
        k=np.sinh(w)*np.exp(-s)
        grad[:3]-=mass*k*K[:,(2,0)[j]]
        ls=np.tanh(np.arctanh(np.clip(lm,-1.+2.e-15,1.-2.e-15))+w)
        grad[6+j]=np.vdot(G,np.kron(P,proj(e))).real-mass*ls
    return -q,-grad
def embed(y,a,c,delta):
    # Valid qutrit Fourier embedding iff c = 1/3.
    V=np.c_[ket(3),unit([0.,1.,1.])]
    w=unit([0.,1.,-1.])
    U=np.kron(I2,V)
    return (1-delta)*np.kron(a,proj(w))+delta*U@y@U.T
def run(job):
    seed,c,mode=job
    rng=np.random.default_rng(seed)
    if mode=='primal':
        v=np.r_[pack(unit(random_vec(rng,(4,4)))),pack(unit(random_vec(rng,(2,2))))]
        if seed%3==0:v*=np.tile(np.r_[np.ones(16),.01*np.ones(16),np.ones(4),.01*np.ones(4)],1)
        s=minimize(pgrad,v,jac=True,args=(c,),method='L-BFGS-B',
            options=dict(maxiter=600,ftol=2.e-15,gtol=1.e-10,maxcor=20))
        y,a=gram(unpack(s.x[:-8],4)),gram(unpack(s.x[-8:],2))
    else:
        v=rng.normal(size=8)*rng.uniform(.1,1.7)
        if seed%2:v[[1,4]]=0.
        if seed%3==1:
            v[:3]=[rng.uniform(.1,.5),0.,rng.uniform(.1,.5)]
            v[3:6]=[np.sqrt(1-c),0.,np.sqrt(c)]
            v[6:]=rng.uniform(.04,.3)*np.array([1.,-1.])
        def loss(v):
            z,d=model(v,c)
            if mode=='active':
                t=abs(v);m=[.12,0.,.12,0.,0.,0.,.18,.18]
                w=np.minimum(0.,t-m)
                z+=.1*np.dot(w,w);d+=.2*np.sign(v)*w
            return z,d
        s=minimize(loss,v,jac=True,method='L-BFGS-B',bounds=[(-5.,5.)]*6+[(-8.,8.)]*2,
             options=dict(maxiter=340,ftol=2.e-15,gtol=1.e-10,maxcor=20))
        _,y,a,b=model(s.x,c,True)
    score,_,_,pr=primal(y,a,c)
    z=embed(y,a,c,.0001) if c==1/3 else None
    return dict(seed=seed,c=c,mode=mode,opt=float(-s.fun),score=score,v=s.x.tolist(),probs=pr,
          y=save_matrix(y),a=save_matrix(a),**(info(z) if z is not None else {}))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=80);p.add_argument('--workers',type=int,default=4)
    opt=p.parse_args()
    rng=np.random.default_rng(3322)
    for f,l in [(pgrad,40),(model,8)]:
        for j in range(6):
            v=rng.normal(size=l)*.7;h=rng.normal(size=l);eps=1.e-5
            d=(f(v+eps*h,1/3)[0]-f(v-eps*h,1/3)[0])/(2*eps)
            if abs(d-h@f(v,1/3)[1])>1.e-6:raise ArithmeticError((d,h@f(v,1/3)[1]))
    with ProcessPoolExecutor(opt.workers) as e,open('results/rare.jsonl','w') as dst:
        for c,N in [(1/3,opt.starts),(.45,30),(.56,30),(.75,30),(.9,25)]:
            for mode in ['dual','active','primal']:
                values=list(e.map(run,[(c1+835727,c,mode) for c1 in range(N)]))
                for d in values:print(json.dumps(d),file=dst,flush=True)
                b=max(values,key=lambda d:d['score'])
                print(c,mode,b['score'],b['seed'],b['opt'],b.get('gap',None),flush=True)
if __name__=='__main__':main()
