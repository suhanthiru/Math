"""Challenge the pointwise Fisher comparison on a two-dimensional support.
Alice's axes are orthogonal. Bob's axes have signed inner product c.
A negative difference falsifies this stronger proposal only.
"""
from cqc import *
from fisher import fs,cs
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import json,argparse
def tilted(c):
    a=np.sqrt((1+c)/2);b=np.sqrt((1-c)/2)
    return np.array([[a,b],[b,-a]])

def calc(m,t,c,w=1.):
    if t=='spin':
        from flow import entropy_slope,classical_slope,filt
        mask=filt(2,1.)
        U=np.kron(fourier(2).real,I2)
        def dissipate(r):
            return r*mask+U@((U@r@U)*mask)@U
        dr=dissipate(m)
        u,d,h=entropy_slope(m,dr)
        s,ds,hs=entropy_slope(reduce(m)[0],reduce(dr)[0])
        d-=np.kron(ds,I2);h-=np.kron(hs,I2);u-=s
        for O in [np.eye(4),np.kron(fourier(2).real,tilted(c))]:
            tab=lambda z:(O.T@z@O).diagonal().real.reshape(2,2)
            q,dq,hq=classical_slope(tab(m),tab(dr))
            u-=w*q;d-=w*(O*dq.ravel())@O.T;h-=w*(O*hq.ravel())@O.T
        return u,h+dissipate(d)
    a=reduce(m)[0]
    u,g=fs(m,t)
    s,d=fs(a,t)
    u-=s;g-=np.kron(d,I2)
    for A in [np.eye(4),np.kron(fourier(2).real,tilted(c))]:
        H=(A.T@m@A).diagonal().real.reshape(2,2)
        v,h=cs(H,t);y,l=cs(H.sum(1,keepdims=True),t)
        u-=w*(v-y);g+=w*(A*(l-h).ravel())@A.T
    return u,g

def target(r,t,c,params):
    bias,corr,extra,scale=params
    s,g=calc(r,t,c,1.+extra)
    a,b=reduce(r)
    for O,D in zip([Z,X],[Z,c*Z+np.sqrt(1-c*c)*X]):
        x=np.trace(a@O).real
        y=np.trace(b@D).real
        p=np.trace(r@np.kron(O,D)).real-x*y
        if abs(p)<corr:
            w=abs(p)-corr
            s+=w*w
            g+=2*w*np.sign(p)*(np.kron(O,D)-x*np.kron(I2,D)-y*np.kron(O,I2))
        if abs(x)<bias:
            w=abs(x)-bias
            s+=w*w
            g+=2*w*np.sign(x)*np.kron(O,I2)
    return s*scale,g*scale

def obj(v,t,c,params):
    w=unpack(v,4)
    s,g=target(gram(w),t,c,params)
    norm=np.vdot(w,w).real
    f=g@w
    return s,pack((f-w*np.vdot(w,f).real/norm)*2/norm)

def start(rng,c,seed):
    a=rng.uniform(.05,.35);b=rng.uniform(.005,.48)
    x=c*Z+np.sqrt(1-c*c)*X
    if seed%3==0:
        return unit(random_vec(rng,(4,4)))
    if seed%3==1:
        r=(np.kron(I2+a*(Z+X),I2+rng.uniform(-.3,.3)*Z)+b*(np.kron(Z,Z)+np.kron(X,x)))/4
    else:
        B=(Z-x)/np.sqrt(2-2*c)
        r=(np.kron(I2+a*(Z+X),I2)+b*np.kron(Z-X,B))/4
    w,U=np.linalg.eigh(r)
    return unit((U*np.sqrt(w.clip(.0001)))@U.conj().T+.001*random_vec(rng,(4,4)))

def trial(arg):
    seed,c,t=arg
    rng=np.random.default_rng(seed)
    W=start(rng,c,seed)
    params=[(.05,.04,0.,1.e3),(.14,.14,0.,30.),(.3,.2,.0,10.),(.03,.12,.001,70.)][seed%4]
    o=minimize(obj,pack(W),args=(t,c,params),method="L-BFGS-B",jac=True,
        options=dict(ftol=1.e-14,gtol=1.e-9,maxiter=400,maxcor=24))
    r=gram(unpack(o.x,4))
    a,b=reduce(r)
    return dict(c=c,t=t,seed=seed,params=params,score=float(calc(r,t,c)[0]),rho=save_matrix(r),
        alpha=[np.trace(a@op).real for op in (Z,X,Y)],**info(r,bases=[(I2,I2),(fourier(2),tilted(c))]))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=20)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--spin',action='store_true')
    a=p.parse_args()
    filename='results/tilt-spin.jsonl' if a.spin else 'results/tilt-fisher.jsonl'
    with ProcessPoolExecutor(a.workers) as pool,open(filename,"w") as f:
        for c in [-1/3,-.5,-.51,-.65,-.92]:
            for t in (['spin'] if a.spin else [.9,.45,.998,.1]):
                r=list(pool.map(trial,[(723000+i,c,t) for i in range(a.starts)]))
                for x in r:print(json.dumps(x),file=f,flush=True)
                m=min(r,key=lambda y:y["score"])
                print(c,t,m["score"],m["gap"],m["seed"],m["alpha"],flush=True)
