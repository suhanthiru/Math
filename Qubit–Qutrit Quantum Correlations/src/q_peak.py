"""Arbitrary Q law, lower bound on largest R probability. Find extremal
Fisher multipliers in the opposite direction. Exploration only.
"""
from beta_law import *
from scipy.special import expit
def run(job):
    k,mode,cut,sw=job
    rng=np.random.default_rng(k)
    if k%3==0:
        T=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))
    elif k%3==1:
        T=rng.normal(size=(3,3))+.0001j*rng.normal(size=(3,3))
    else:
        T=fourier(3)*rng.uniform(.5,1.,3)+.01*rng.normal(size=(3,3))
    v=np.r_[pack(T),rng.normal()+rng.choice([0.,1.,-3.,-7.,-15.]),rng.normal()]
    def chart(t):
        w=cut+(1.-cut)*expit(t[-2])
        m=(1.-w)*expit(t[-1])
        return beta(t[:-2],[w,m,1.-w-m])
    def fn(t):
        B=chart(t)
        if sw==1:return max(coefficient(B,mode,x) for x in range(2))
        return coefficient(B,mode,False)
    z=minimize(fn,v,method='BFGS',options=dict(maxiter=100,gtol=5.e-8))
    B=chart(z.x)
    d=coefficient(B,mode,False,True)
    a=coefficient(B,mode,True)
    return dict(k=k,cut=cut,sw=sw,objective=z.fun,other=a,B=save_matrix(B),**d)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=12)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--modes',nargs='+',default=['simpson'])
    p.add_argument('--cuts',nargs='+',type=float,default=[.70,.73,.75,.77,.78,.79,.80,.82,.85])
    p.add_argument('--out',default='results/q-peak.jsonl')
    p.add_argument('--sw',nargs='+',type=int,default=[0])
    arg=p.parse_args()
    with ProcessPoolExecutor(arg.workers) as pool,open(arg.out,'w') as f:
        for cut in arg.cuts:
            for mode in arg.modes:
                for sw in arg.sw:
                    d=list(pool.map(run,[(223019+k,mode,cut,sw) for k in range(arg.starts)]))
                    for r in d:print(json.dumps(r),file=f,flush=True)
                    y=min(d,key=lambda r:r['objective'])
                    print(mode,cut,sw,round(y['objective'],7),round(y['other'],5),np.round(y['spec'],4),
                            np.round(y['p'],4),np.round(y['q'],4),flush=True)
