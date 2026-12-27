"""Sensitivity of the paired comparison to how target loss is matched."""
import experiment as e
from summarize import read, interval
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict

def replay(row):
    x,theta,stream,_ = e.setup(int(row['seed']))
    opt = e.Optimizer(theta,row['arm'],row['lr'])
    order = e.batches(stream,16)
    for _ in range(int(row['t1'])):
        idx = next(order)
        previous,theta = theta,opt.step(theta,e.gradient(theta,x[idx],e.LABELS[idx]))
    target = row['target']
    def state(f):
        point = previous+f*(theta-previous)
        h,z = e.forward(point,x)
        loss,errors = e.score(z)
        assert errors==0
        return loss,h,e.unpack(point)[1]
    assert abs(state(0)[0]-row['ce0'])<1e-12 and abs(state(1)[0]-row['ce1'])<1e-12
    lo,hi = 0.,1.
    for _ in range(45):
        mid = (lo+hi)/2
        if state(mid)[0]>target:
            lo = mid
        else:
            hi = mid
    assert abs(state(mid)[0]-target)<1e-13
    closest = int(abs(np.log(row['ce0']/target))>abs(np.log(row['ce1']/target)))
    samples = []
    for name,f in [('linear_metric',row['frac']),('weight_segment',mid),
                   ('nearest_log_loss',closest),('first_below',1.)]:
        if name=='linear_metric':
            loss,m = target,row
        else:
            loss,h,w = state(f)
            m = e.geometry(h,w)
        samples.append(dict(suite=row['suite'],seed=int(row['seed']),arm=row['arm'],method=name,
                            t=row['t0']+f,ce=loss,R=m['R'],NC1=m['NC1'],D=m['D']))
    return samples

def main():
    tasks = [row for suite in ('base','fresh') for row in read(suite,'crossings')
             if row['arm'] in ('AD','SC') and row['lr']==.01 and row['target']==.01]
    assert len(tasks)==200
    with ProcessPoolExecutor(max_workers=3) as pool:
        records = [r for block in pool.map(replay,tasks) for r in block]
    e.save_csv(e.ROOT/'tables'/'crosscheck.csv',records)
    groups = defaultdict(dict)
    for r in records:
        groups[r['suite'],r['method']][r['arm'],r['seed']] = r
    summaries = []
    for (suite,method),g in groups.items():
        ids = sorted(s for a,s in g if a=='SC')
        def diff(k):
            return np.array([g['AD',s][k]-g['SC',s][k] for s in ids])
        R,NC = diff('R'),diff('NC1')
        lo,hi,_ = interval(R)
        summaries.append(dict(suite=suite,method=method,n=len(ids),
                              R_higher_NC1_lower=int(np.sum((R>0)&(NC<0))),
                              R_lower_NC1_higher=int(np.sum((R<0)&(NC>0))),
                              median_R_diff=np.median(R),lo_R=lo,hi_R=hi,
                              median_NC1_diff=np.median(NC),median_D_diff=np.median(diff('D')),
                              max_ce_error=max(abs(v['ce']-.01) for v in g.values())))
        print(suite,method,summaries[-1]['R_higher_NC1_lower'],summaries[-1]['R_lower_NC1_higher'],np.median(R))
    e.save_csv(e.ROOT/'tables'/'crosscheck_summary.csv',summaries)
if __name__=='__main__':
    main()
