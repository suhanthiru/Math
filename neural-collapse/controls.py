"""Exploratory speed and row-centering controls (see followup.md)."""
import experiment as e
import numpy as np
from concurrent.futures import ProcessPoolExecutor

def calibration_loss(args):
    seed,arm,lr = args
    x,theta,stream,branch = e.setup(seed)
    theta,_ = e.common_start(x,theta,stream)
    opt = e.Optimizer(theta,arm,lr)
    opt.wd = 1e-5/lr
    order = e.batches(branch,16)
    for _ in range(500):
        idx = next(order)
        theta = opt.step(theta,e.gradient(theta,x[idx],e.LABELS[idx]))
    return e.score(e.forward(theta,x)[1])[0]

def calibrate(pool):
    rows = []
    def evaluate(arm,lr):
        seeds = range(100,105)
        losses = list(pool.map(calibration_loss,[(j,arm,lr) for j in seeds]))
        rows.extend(dict(trial=trial,seed=j,arm=arm,lr=lr,
                         wd=1e-5/lr,ce=ce) for j,ce in zip(seeds,losses))
        return np.median(np.log(losses))
    trial = 0
    target = evaluate('SD',.01)
    lo,hi = .00001,.01
    trial = 1
    assert evaluate('AD',lo)>target
    trial = 2
    assert evaluate('AD',hi)<target
    for trial in range(3,19):
        step = np.sqrt(lo*hi)
        value = evaluate('AD',step)
        if value>target:
            lo = step
        else:
            hi = step
    print('AdamW step',step,'calibrated CE',np.exp(value),'target CE',np.exp(target),flush=True)
    return step,rows

def project(seed):
    x,theta,stream,_ = e.setup(seed)
    def center(param):
        w = e.unpack(param)[1]
        w -= w.mean(1,keepdims=True)
        return param
    projected = center(theta.copy())
    opt,alt = (e.Optimizer(theta,'AD',.01) for _ in range(2))
    order = e.batches(stream,16)
    max_weight_error,max_output_error = 0.,0.
    for t in range(4001):
        if t%100==0:
            max_weight_error = max(max_weight_error,np.max(abs(center(theta.copy())-projected)))
            h,z = e.forward(theta,x)
            hp,zp = e.forward(projected,x)
            max_output_error = max(max_output_error,np.max(abs(z-z.mean(1,keepdims=True)-zp)))
        if t==4000:
            break
        idx = next(order)
        theta = opt.step(theta,e.gradient(theta,x[idx],e.LABELS[idx]))
        projected = center(alt.step(projected,e.gradient(projected,x[idx],e.LABELS[idx])))
    raw = e.geometry(h,e.unpack(theta)[1])
    alt_metrics = e.geometry(hp,e.unpack(projected)[1])
    return dict(seed=seed,max_weight_error=max_weight_error,max_logit_error=max_output_error,
                **{key+suffix:m[key] for m,suffix in [(raw,''),(alt_metrics,'_projected')]
                   for key in ['R','NC1','D','rowsum','dual','centered_dual']})

def main():
    folder = e.ROOT/'logs'/'calibrated'
    folder.mkdir(parents=True,exist_ok=True)
    with ProcessPoolExecutor(max_workers=4) as pool:
        step,rows = calibrate(pool)
        e.save_csv(folder/'tuning.csv',rows)
        jobs = [('calibrated',j,arm,lr,4000,96,.35,16,True)
                for j in range(20) for arm,lr in [('AD',step),('SD',.01)]]
        records,matches,ends,traces = [],[],[],[]
        for rows,matched,end,trace in pool.map(e.run,jobs):
            records.extend(rows)
            matches.extend(matched)
            ends.append(end)
            traces.append(trace)
        e.save_csv(folder/'metrics.csv',records)
        e.save_csv(folder/'crossings.csv',matches)
        e.save_csv(folder/'runs.csv',ends)
        stacked = np.stack(traces)
        np.savez_compressed(folder/'training.npz',ce=stacked[:,:,0],errors=stacked[:,:,1].astype('uint8'))
        projections = list(pool.map(project,range(20)))
        e.save_csv(folder/'centering.csv',projections)
        print('Maximum projected logit error',max(row['max_logit_error'] for row in projections))

if __name__=='__main__':
    main()
