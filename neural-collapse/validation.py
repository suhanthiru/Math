"""Frozen fresh-seed replication and a matched-coefficient gated run."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import experiment as e
import reduced as r
from summarize import interval

def fresh_run(seed):
    data = []
    for arm in ('AD','SC','SD','AC'):
        job = ('fresh',seed,arm,.01,4000,96,.35,16,False)
        rows,cross,end,trace = e.run(job)
        data.append((rows,cross,end,trace))
    return data

def fresh():
    folder = e.ROOT/'logs'/'fresh'
    folder.mkdir(exist_ok=True,parents=True)
    records,matches,ends,traces = [],[],[],[]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for group in pool.map(fresh_run,range(20,100)):
            for rows,matched,end,trace in group:
                records.extend(rows)
                matches.extend(matched)
                ends.append(end)
                traces.append(trace)
            if len(ends)%80==0:
                print(len(ends),'fresh runs',flush=True)
    e.save_csv(folder/'metrics.csv',records)
    e.save_csv(folder/'crossings.csv',matches)
    e.save_csv(folder/'runs.csv',ends)
    array = np.stack(traces)
    np.savez_compressed(folder/'training.npz',ce=array[:,:,0],errors=array[:,:,1].astype('uint8'))
    contrasts = []
    for phase,rows in [('end',ends),('ce_0.01',[m for m in matches if m['target']==.01])]:
        lookup = {(v['arm'],v['seed']):v for v in rows}
        for arm in ('SC','SD','AC'):
            ids = [seed for seed in range(20,100) if ('AD',seed) in lookup and (arm,seed) in lookup]
            def values(a,key):
                return np.array([lookup[a,seed][key] for seed in ids])
            reversal = (values('AD','R')>values(arm,'R')) & (values('AD','NC1')<values(arm,'NC1'))
            print(phase,arm,'R higher and NC1 lower',int(reversal.sum()),'/',len(ids))
            for key in ['R','NC1','D','within','between','rowsum','parallel','orthogonal']:
                if phase!='end' and key in ('parallel','orthogonal'):
                    continue
                ad,other = values('AD',key),values(arm,key)
                diff = ad-other
                lo,hi,coverage = interval(diff)
                contrasts.append(dict(phase=phase,comparator=arm,metric=key,pairs=len(ids),
                                      AD_median=np.median(ad),comparator_median=np.median(other),
                                      median_delta=np.median(diff),lo=lo,hi=hi,coverage=coverage,
                                      negative=int((diff<0).sum()),positive=int((diff>0).sum()),
                                      R_higher_NC1_lower=int(reversal.sum())))
    e.save_csv(e.ROOT/'tables'/'fresh.csv',contrasts)

def batch_gradient(x,n):
    a,w = x[:,:,:n],x[:,:,n:]
    gap = a[:,:,:,None]*(w[:,:,None,1:]-w[:,:,None,:1])
    odds = np.exp(gap)
    s = odds.sum(-1,keepdims=True)
    prob = odds/(1+s)
    residual = np.concatenate((-prob.sum(-1,keepdims=True),prob),axis=-1)
    ga = (residual*w[:,:,None,:]).sum(-1)
    gw = (residual*a[:,:,:,None]).sum(-2)
    return np.concatenate((ga,gw),axis=-1)/(n*x.shape[1]),s,gap

def weak_decay():
    k,n,wd,lr = 4,16,.001,.01
    col = r.equilibrium(k,n,wd,r.EPS)
    optimum = r.stack(col,k,n)
    expected_norm = abs(col[n:].sum())*np.sqrt(k)
    g = batch_gradient(optimum[None,:,:],n)[0]
    np.testing.assert_allclose(wd*optimum,-g[0]/(abs(g[0])+r.EPS),rtol=1e-12)
    x = np.array([optimum+np.random.default_rng(seed).normal(0,.15,optimum.shape)
                  for seed in range(400,408)])
    opt = e.Optimizer(x,'AD',lr)
    assert opt.wd==wd
    lowest = np.full(8,np.inf)
    rows = []
    for t in range(2000001):
        grad,s,gap = batch_gradient(x,n)
        lowest = np.minimum(lowest,-gap.max(axis=(1,2,3)))
        if t in (0,1,10,100,1000,4000,10000,40000,100000,200000,400000,600000,
                 800000,1000000,1200000,1400000,1600000,1800000,2000000):
            if t==0:
                for i,v in enumerate(x):
                    np.testing.assert_allclose(grad[i],r.evaluate(v,n)[2],atol=1e-15,rtol=1e-5)
            for j,v in enumerate(x):
                h,w = r.arrays(v,n)
                rows.append(dict(seed=400+j,arm='AD',lr=lr,wd=wd,t=t,ce=np.log1p(s[j]).mean(),
                                 min_margin=lowest[j],residual=np.max(abs(v-optimum)),
                                 predicted_norm=expected_norm,**e.geometry(h,w)))
            print(t,np.max(abs(x-optimum)),rows[-1]['rowsum'],flush=True)
        if t<2000000:
            x = opt.step(x,grad)
    folder = e.ROOT/'logs'/'gated'
    folder.mkdir(parents=True,exist_ok=True)
    e.save_csv(folder/'matched_decay.csv',rows)
    assert np.all(lowest>0)
    assert np.max(abs(x-optimum))<1e-5

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('checks',nargs='+',choices=['fresh','weak'])
    for check in ap.parse_args().checks:
        if check=='fresh':
            fresh()
        else:
            weak_decay()
