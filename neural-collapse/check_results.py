"""Check numerical claims directly against per-seed logs, without the plot or table code."""
import csv
from pathlib import Path
from statistics import median
from math import isclose
ROOT = Path(__file__).resolve().parent

def read(path):
    with (ROOT/path).open(encoding='utf8',newline='') as f:
        return list(csv.DictReader(f))

def select(suite,table='runs',target=None,step=None):
    rows = read('logs/'+suite+'/'+table+'.csv')
    result = {}
    for r in rows:
        if suite=='base' and float(r['lr'])!=.01:
            continue
        if target is not None and float(r['target'])!=target:
            continue
        if step is not None and int(r['t'])!=step:
            continue
        key = r['arm'],int(r['seed'])
        assert key not in result
        result[key] = r
    return result

def at(data,a,key):
    return [float(r[key]) for (arm,_),r in sorted(data.items()) if arm==a]

def diff(data,key,a='AD',b='SC'):
    ids = sorted(seed for arm,seed in data if arm==a)
    assert ids==sorted(seed for arm,seed in data if arm==b)
    return [float(data[a,s][key])-float(data[b,s][key]) for s in ids]

def pattern(data):
    return sum(x>0 and y<0 for x,y in zip(diff(data,'R'),diff(data,'NC1'),strict=True))

def near(actual,expected,tol):
    assert isclose(actual,expected,abs_tol=tol,rel_tol=0),(actual,expected,tol)

def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    base = select('base')
    for arm,expected in [('SC',(62.5,.003775,.8142,.03575,.09449)),('SD',(62.5,.000940,1.1782,.04667,.10415)),
                         ('AD',(11,.0000036445,1.0129,.02705,.10455)),('AC',(11,.002970,.02764,.01292,.06253))]:
        for name,val,tol in zip(('first','ce','R','NC1','D'),expected,(0,5e-7,5e-5,5e-6,5e-6)):
            near(median(at(base,arm,name)),val,tol)
        assert sum(at(base,arm,'relapses'))==0
    for suite,n_end,n_match,d_better in [('base',20,1,10),('fresh',75,9,51)]:
        end = select(suite)
        loss = select(suite,'crossings',target=.01)
        assert pattern(end)==n_end and pattern(loss)==n_match
        assert sum(x<0 for x in diff(end,'D'))==d_better
        assert min(diff(end,'R',b='AC'))>0
        assert all(float(r['t0'])>=float(end[key]['stable']) for key,r in loss.items())
        print(suite,'higher R and lower NC1 at endpoint and CE 0.01:',n_end,n_match)
        if suite=='fresh':
            for d,expected in [(diff(end,'R'),(.186,.211,.223)),(diff(loss,'R'),(-.035,-.012,.006))]:
                assert len(d)==80
                for v,tgt in zip((sorted(d)[30],median(d),sorted(d)[49]),expected):
                    near(v,tgt,.0005)
            assert min(diff(end,'orthogonal'))>0
            assert sum(x<0 for x in diff(end,'parallel'))==75
    assert sum(x<0 for x in diff(base,'R',b='SD'))==19
    near(median(at(base,'SD10','R')),.8135,.00005)
    assert sum(x<0 for x in diff(select('digits'),'R'))==19
    for arm,val in [('AD',.0974),('SC',.0711)]:
        near(median(at(select('long'),arm,'D')),val,.00005)
    rows = read('tables/decomposition.csv')
    initial = {(r['arm'],int(r['seed'])):r for r in rows if r['t']!='4000'}
    last = {(r['arm'],int(r['seed'])):r for r in rows if r['t']=='4000'}
    assert max(diff(last,'parallel'))<0 and min(diff(last,'orthogonal'))>0
    for arm,val in [('AD',.964),('SC',.945)]:
        near(median(at(last,arm,'fraction_outside')),val,.0005)
    for key,v0,v1 in [('within',6.46,20.26),('between',1.99,20.05)]:
        near(median(at(initial,'AD',key)),v0,.005)
        near(median(at(last,'AD',key)),v1,.005)
    tuned = select('calibrated','metrics',step=500)
    for arm,ce in [('AD',.00889),('SD',.00941)]:
        near(median(at(tuned,arm,'ce')),ce,.000005)
    for key,num in [('R',20),('NC1',20),('D',16)]:
        assert sum(x<0 for x in diff(tuned,key,b='SD'))==num
    gated = select('gated','training',step=120000)
    near(max(at(gated,'AD','residual')),1.19e-6,.005e-6)
    assert max(at(gated,'SC','rowsum'))<1e-9
    # The norm of a 4x4 row-sum perturbation is bounded by 4*sqrt(4) times the entrywise error.
    for v,err in zip(at(gated,'AD','rowsum'),at(gated,'AD','residual')):
        assert abs(v-6.666610849460384)<=8*err+1e-12
        near(v,6.667,.0005)
    weak = select('gated','matched_decay',step=2000000)
    assert max(at(weak,'AD','residual'))<4.93e-10
    assert max(abs(v-.08246341960338) for v in at(weak,'AD','rowsum'))<1e-8
    momentum = read('tables/momentum.csv')
    assert len(momentum)==60
    assert max(float(x['max_parameter_error']) for x in momentum)<1e-10
    table = read('tables/crosscheck_summary.csv')
    assert len(table)==8
    for row in table:
        if row['method']=='weight_segment':
            assert float(row['max_ce_error'])<1e-13
            assert int(row['R_higher_NC1_lower'])==dict(base=1,fresh=9)[row['suite']]
            assert int(row['R_lower_NC1_higher'])==dict(base=10,fresh=29)[row['suite']]
    print('Headline values, paired contrasts, controls and gated predictions verified.')
if __name__=='__main__':
    main()
