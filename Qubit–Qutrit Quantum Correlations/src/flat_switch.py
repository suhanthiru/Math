"""Constrained search using switches between phases. All minima refer to a LOWER BOUND.
The score is the normalized loss plus odd term minus the crossed deficit.
A negative value ONLY shows that the tested relaxation is insufficient.
"""
from flat_pulse import *
from flat_reverse import rev
from coherence_relax import mean
from scipy.special import expit,logit
from functools import partial
import math

def fraction(B):
    a,U=eigh(B)
    p=B[0,0]
    r=U[0]**2
    return (p-r@mean(a,a)@r)/(p*(1.-p))

def cuttest(B,x,z,kind,model,scale,detail=False):
    return runone(B,x,z,kind,model,scale,detail)

def onec(job):
    i,model,kind,mode,warm,cut,it=job
    rng=np.random.default_rng(453690+i)
    t=1.e-4
    bounds=[(logit(t),logit(.9)),(logit(t),0.),(.0001,1.-t),(0.,np.pi/2)]+[(-1.+t,1.-t)]*4
    if kind=="complex":bounds+=[(-1.57,1.57)]
    v=np.array(warm)
    v[:2]=logit(v[:2])
    if i%2==0:
        v[2]*=rng.uniform(.68,.91)
    if i%4==1:
        v[0]+=2.;v[1]+=2.
    if i%3==0:
        v[3]=rng.uniform(.0,.12)
    if kind=="complex":
        if len(v)==8:v=np.r_[v,rng.uniform(-.21,.21)]
    else:v=v[:8]
    v=np.clip(v,*np.array(bounds).T)
    rows=[]
    def fn(v,detail=False):
        y=v.copy()
        y[:2]=expit(y[:2])
        B,x,z=parameter(y)
        if abs(x[0]-x[1])<.00025:return 50.
        p=np.array([y[0],1-y[0]])
        val=(k(p@x,abs(p@z))-p@k(x,abs(z)))/(x[0]-x[1])**2/p.prod()
        if not detail and val<=0.:return 10.-val
        s=fraction(B)
        m=cuttest(B,x,z,kind,model,mode,detail)
        if detail:
            return dict(i=i,model=model,kind=kind,mode=mode,sq=s,cut=cut,v=y.tolist(),**m)
        return (m+1e-8)/max(val,1e-7)
    def con(v):
        y=v.copy()
        y[:2]=expit(y[:2])
        return -rev(parameter(y)[0],cut)
    try:
        res=minimize(fn,v,constraints=[dict(type='ineq',fun=con)],bounds=bounds,method='SLSQP',
               options=dict(maxiter=it,ftol=5.e-8))
        row=fn(res.x,True)
        if isinstance(row,dict) and row['e']>1e-6 and rev(np.array(row['B']),cut)<1.e-5:
            rows.append(dict(steps=res.nit,reverse=rev(np.array(row['B']),cut),**row))
    except Exception as e:
        print(i,type(e).__name__,str(e),flush=True)
    return rows

def main():
    pa=argparse.ArgumentParser()
    pa.add_argument("--modes",nargs="+",default=["log/real/pulse","log/complex/pulse"])
    pa.add_argument("--starts",type=int,default=8)
    pa.add_argument("--iters",type=int,default=55)
    pa.add_argument("--workers",type=int,default=3)
    pa.add_argument("--warm",default="results/flat-reverse.jsonl")
    pa.add_argument("--cut",nargs="+",default=[.215],type=float)
    pa.add_argument("--out",default="results/flat-switch.jsonl")
    a=pa.parse_args()
    data=sorted((json.loads(l) for l in open(a.warm)),key=lambda r:r['ratio'])
    import contextlib
    scope=ProcessPoolExecutor(a.workers) if a.workers>1 else contextlib.nullcontext(None)
    with scope as pool,open(a.out,"w") as f:
        for cut in a.cut:
            for mode in a.modes:
                rows=[]
                jobs=[(i,*mode.split("/"),data[(i*7)%len(data)]["v"],cut,a.iters) for i in range(a.starts)]
                mapper=pool.map if pool is not None else map
                for batch in mapper(onec,jobs):
                    for row in batch:
                        print(json.dumps(row),file=f,flush=True);rows.append(row)
                if rows:
                    r=min(rows,key=lambda y:y['ratio'])
                    print(mode,cut,len(rows),r["i"],r["ratio"],r["score"],r["sq"],
                          np.round(r["v"],5),np.round(r["shape"],4),flush=True)
                else:print(mode,cut,'no rows',flush=True)
if __name__=="__main__":main()
