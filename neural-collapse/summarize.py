"""Build seed-wise paired comparisons and coverage reports. Requires NumPy only."""
from experiment import ROOT, TARGETS, save_csv
import csv
import math
from collections import defaultdict
import numpy as np

SUITES = ('base','fork','long','full','low','digits','calibrated')
KEYS = ('ce','within','between','R','NC1','D','rowsum','shift','dual','centered_dual')
CONTRASTS = [('AD','SC'),('AD','SD'),('AC','SC'),('A0','S0'),('AD','AC'),
             ('SD','SC'),('SD10','SC'),('AD10','SD10'),('AD10','AD'),
             ('AD','A0'),('SC','S0'),('AC','A0')]

def read(suite,table):
    def number(s):
        try:
            return float(s) if s else np.nan
        except ValueError:
            return s
    with (ROOT/'logs'/suite/(table+'.csv')).open(encoding='utf8') as f:
        return [{k:number(v) for k,v in row.items()} for row in csv.DictReader(f)]

def interval(d):
    # Two-sided distribution-free order-statistic interval for an iid population median.
    n = len(d)
    good = [(i,1-2*sum(math.comb(n,j) for j in range(i+1))/(2**n))
            for i in range(n//2)]
    good = [(i,c) for i,c in good if c>=.95]
    if not good:
        return np.nan,np.nan,np.nan
    i,coverage = good[-1]
    values = np.sort(d)
    return values[i],values[-1-i],coverage

def checkpoints(suite):
    runs = read(suite,'runs')
    first = {(r['lr'],r['seed'],r['arm']):r['first'] for r in runs}
    rates = sorted(set(r['lr'] for r in runs)) if suite!='calibrated' else ['tuned']
    for rate in rates:
        checkpoints = defaultdict(lambda:defaultdict(dict))
        def add(label,row):
            if rate=='tuned' or row['lr']==rate:
                key = row['arm']
                assert row['seed'] not in checkpoints[label][key]
                checkpoints[label][key][row['seed']] = row
        for r in runs:
            add('end',r)
        for row in read(suite,'metrics'):
            if row['t'] in (0,500,4000):
                add('step_%d'%row['t'],row)
            t0 = first[row['lr'],row['seed'],row['arm']]
            if row['t']-t0 in (0,100,500,1000,3000):
                add('post_%d'%(row['t']-t0),row)
        for v in TARGETS:
            for arm in checkpoints['end']:
                checkpoints['ce_%g'%v][arm] = {}
        for row in read(suite,'crossings'):
            row['ce'] = row['target']
            row['t'] = row['t0']+row['frac']
            row['errors'] = 0
            add('ce_%g'%row['target'],row)
        yield rate,checkpoints

def main():
    out = ROOT/'tables'
    out.mkdir(exist_ok=True)
    summary,paired,coverage = [],[],[]
    for suite in SUITES:
        for rate,check in checkpoints(suite):
            for phase,groups in check.items():
                meta = dict(suite=suite,rate=rate,phase=phase)
                for arm,seeds in groups.items():
                    rows = list(seeds.values())
                    coverage.append(dict(**meta,arm=arm,n=len(rows),
                                         nonzero_error=sum(r['errors']>0 for r in rows)))
                    if not rows:
                        continue
                    med = {k:np.median([r[k] for r in rows]) for k in ('t',)+KEYS}
                    summary.append(dict(**meta,arm=arm,n=len(rows),**med))
                for a,b in CONTRASTS:
                    if a not in groups or b not in groups:
                        continue
                    ids = sorted(groups[a].keys() & groups[b].keys())
                    if not ids:
                        continue
                    for k in ('t',)+KEYS:
                        x,y = [np.array([groups[arm][i][k] for i in ids]) for arm in (a,b)]
                        d = x-y
                        lo,hi,conf = interval(d)
                        paired.append(dict(**meta,a=a,b=b,metric=k,n=len(ids),
                                           a_median=np.median(x),b_median=np.median(y),
                                           median_delta=np.median(d),mean_delta=np.mean(d),
                                           lo=lo,hi=hi,coverage=conf,negative=int((d<0).sum()),
                                           positive=int((d>0).sum())))
    save_csv(out/'medians.csv',summary)
    save_csv(out/'paired.csv',paired)
    save_csv(out/'coverage.csv',coverage)
    print(len(summary),'groups,',len(paired),'paired summaries')
if __name__=='__main__':
    main()
