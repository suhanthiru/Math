"""Validate every training trace, crossing, matched prefix and saved diagnostic."""
import experiment as e
from summarize import SUITES, read, interval
from collections import defaultdict
import numpy as np
import hashlib

def verify():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    assert hashlib.sha256((e.ROOT/'data'/'optdigits.tra').read_bytes()).hexdigest()==(
        'e1b683cc211604fe8fd8c4417e6a69f31380e0c61d4af22e93cc21e9257ffedd')
    assert interval(range(20))[:2]==(5,14)
    count,obs,matched,reported = 0,0,0,0
    starts = defaultdict(set)
    prefixes = {}
    for suite in (*SUITES,'fresh'):
        runs = read(suite,'runs')
        with np.load(e.ROOT/'logs'/suite/'training.npz') as arc:
            ce,bad = arc['ce'],arc['errors']
        steps = 40000 if suite=='long' else 4000
        assert ce.shape==bad.shape==(len(runs),steps+1)
        assert np.isfinite(ce).all() and np.min(ce)>0 and np.max(bad)<=e.N
        assert len(runs)==dict(base=480,calibrated=40,fresh=320).get(suite,160)
        count += len(runs)
        obs += ce.size
        index = {(row['seed'],row['arm'],row['lr']):i for i,row in enumerate(runs)}
        assert len(index)==len(runs)
        keys = set(index)
        if suite=='fresh':
            assert keys=={(s,a,.01) for s in range(20,100) for a in ('AD','SD','AC','SC')}
        elif suite=='calibrated':
            lr_ad = read('calibrated','tuning')[-1]['lr']
            assert keys=={(s,a,l) for s in range(20) for a,l in [('AD',lr_ad),('SD',.01)]}
        else:
            assert keys=={(float(job[1]),job[2],job[3]) for job in e.jobs(suite)}
        expected = {}
        row_sum = []
        metrics = read(suite,'metrics')
        initial = { (r['seed'],r['arm'],r['lr']):r['rowsum'] for r in metrics if r['t']==0 }
        for key,i in index.items():
            row = runs[i]
            seed,arm,lr = key
            if suite=='calibrated':
                assert np.isclose(row['wd']*lr,1e-5,rtol=1e-12,atol=0)
            ok = bad[i]==0
            assert ok.any() and ok[-1] and row['errors']==0
            assert np.argmax(ok)==row['first']
            stable = 0 if ok.all() else int(np.flatnonzero(~ok)[-1])+1
            assert stable == row['stable']
            assert (ok[:-1]&~ok[1:]).sum()==row['relapses']
            assert ce[i,-1]==row['ce']
            inputs = 'fork' if suite in ('calibrated','fork') else 'base' if suite in ('long','full','base') else suite
            starts[inputs,seed].add(row['initial'])
            if (suite in ('base','fork') and lr==.01):
                prefixes[suite,key] = (ce[i].copy(),bad[i].copy())
            if suite=='long' or (suite=='calibrated' and arm=='SD'):
                ref = prefixes['base' if suite=='long' else 'fork',key]
                assert np.array_equal(ce[i,:4001],ref[0])
                assert np.array_equal(bad[i,:4001],ref[1])
            for target in e.TARGETS:
                ids = np.flatnonzero((ce[i,:-1]>=target)&(ce[i,1:]<=target)&
                                     (ce[i,:-1]>ce[i,1:])&ok[:-1]&ok[1:])
                if len(ids):
                    expected[key,target] = ids[0]
            if arm.startswith('S'):
                # Softmax gradients sum to zero across readout classes.
                wd = row['wd']
                if arm=='SC':
                    poly = np.roots([1,-(1.9-lr*wd),.9])
                    assert np.isreal(poly).all()
                    a,b = poly
                    coeff = (1-lr*wd-b)/(a-b)
                    row_sum.append(lambda t,a=a,b=b,c=coeff:abs(c*a**t+(1-c)*b**t))
                else:
                    row_sum.append(lambda t,d=1-lr*wd:d**t)
            else:
                row_sum.append(None)
        for r in metrics:
            key = r['seed'],r['arm'],r['lr']
            i,t = index[key],int(r['t'])
            assert r['ce']==ce[i,t] and r['errors']==bad[i,t]
            assert r['rank']==e.K-1 and 0<=r['D']<=np.sqrt(2)
            assert abs(r['R']-r['within']/r['between'])<1e-12 and r['NC1']>=0
            # Orthogonal projection identity, using the cosine from each duality metric.
            assert abs(1-r['dual']**2/2-np.sqrt(1-r['shift']**2)*(1-r['centered_dual']**2/2))<1e-12
            if row_sum[i]:
                assert abs(r['rowsum']-initial[key]*row_sum[i](t))<1e-9
        reported += len(metrics)
        for row in read(suite,'crossings'):
            key = row['seed'],row['arm'],row['lr']
            i,target = index[key],row['target']
            j = expected.pop((key,target))
            assert j==row['t0'] and j+1==row['t1']
            assert ce[i,j]==row['ce0'] and ce[i,j+1]==row['ce1']
            f = row['frac']
            assert 0<=f<=1 and abs((1-f)*np.log(ce[i,j])+f*np.log(ce[i,j+1])-np.log(target))<1e-12
            for name in ('R','D'):
                assert abs((1-f)*row[name+'0']+f*row[name+'1']-row[name])<1e-12
            matched += 1
        assert not expected
        print(suite,len(runs),'runs,',len(metrics),'checkpoints,',
              sum(r['relapses']>0 for r in runs),'runs with relapses')
    assert all(len(s)==1 for s in starts.values())
    assert set(starts)==({(s,seed) for s in ('base','fork','low','digits') for seed in range(20)}
                         | {('fresh',seed) for seed in range(20,100)})
    for seed in range(20):
        data = e.digits_data()
        x,digits,idx = e.digits_sample(seed)
        assert len(set(idx))==64 and len(set(digits))==4
        assert np.array_equal(data[idx,-1],digits[e.LABELS])
        assert np.max(abs(x.mean(0)))<1e-12
    for row in read('calibrated','centering'):
        assert row['max_weight_error']<1e-8 and row['max_logit_error']<1e-8
        assert abs(row['dual_projected']-row['centered_dual'])<1e-10
        assert row['rowsum_projected']<1e-12
    for row in read('gated','training'):
        assert row['min_margin']>0
        if row['t']==120000:
            assert row['residual']<1e-5 and row['D']<1e-5 and row['R']<1e-12
    weak = read('gated','matched_decay')
    assert len([r for r in weak if r['t']==2000000])==8
    for r in weak:
        assert r['min_margin']>0 and r['ce']>0
        if r['t']==2000000:
            assert r['residual']<1e-5 and abs(r['rowsum']-r['predicted_norm'])<1e-5
    print(count,'runs,',obs,'loss/error pairs,',reported,'geometry measurements,',matched,'crossings verified.')
    print('Initial states, full prefixes, SGD row-sum dynamics, duality projection, UCI data and gated checks passed.')

if __name__=='__main__':
    verify()
