"""Probe sharpness of a Fisher comparison at fixed concentration or
on either side of it. For p uniform let m^2=(3 sum q^2 - 1)/2.
Arguments cut, - or + mean m≤cut or m≥cut respectively.
"""
from beta_law import *
U=fourier(3)
def chart(v):
    z=beta(v,[1/3]*3)
    m=abs(z[0,1]+z[1,2]+z[2,0])
    return z,m
def run(job):
    k,mode,cut,sw=job
    rng=np.random.default_rng(k)
    v=rng.normal(size=18)
    T=unpack(v,3)
    if k%3==0:
        T=U*np.sqrt([(.5+cut)*2,.8*(1-cut),1.2*(1-cut)])+.005*T
    elif k%3==1:T=T.real+.01*T
    else:
        a,b,c,d=rng.normal(size=4)
        T=np.array([[d,c,c],[c,a,b],[c,b,a]])+T*.003
    v=pack(T)
    def fn(t):
        B,m=chart(t)
        return coefficient(B,mode,sw)+max((2*sw-1)*(cut-m),0.)*30.
    z=minimize(fn,v,method='L-BFGS-B',options=dict(maxiter=80,ftol=3.e-13,maxls=50))
    b,m=chart(z.x)
    d=coefficient(b,mode,sw,True)
    a=coefficient(b,mode,1-sw)
    return dict(k=k,m=m,cut=cut,sw=sw,objective=z.fun,other=a,B=save_matrix(b),**d)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=12)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--modes',nargs='+',default=['resolvent'])
    p.add_argument('--cuts',nargs='+',type=float,default=[.4,.46,.49,.5,.53,.56,.6,.7])
    p.add_argument('--out',default='results/beta-concentration.jsonl')
    arg=p.parse_args()
    with ProcessPoolExecutor(arg.workers) as pool,open(arg.out,'w') as f:
        for cut in arg.cuts:
            for mode in arg.modes:
                for sw in range(2):
                    d=list(pool.map(run,[(210031+k,mode,cut,sw) for k in range(arg.starts)]))
                    for r in d:print(json.dumps(r),file=f,flush=True)
                    y=min(d,key=lambda r:r['objective'])
                    print(mode,cut,sw,round(y['objective'],7),round(y['m'],5),round(y['other'],5),
                     np.round(y['spec'],4),np.round(y['q'],4),flush=True)
