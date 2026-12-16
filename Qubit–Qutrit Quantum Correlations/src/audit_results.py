"""Recompute the screen counts and numerical summaries from the archive.
This does not replace rechecking the actual inputs with replay.py or separable.py.
"""
from collections import Counter
from pathlib import Path
import json
import numpy as np
from flint import arb,ctx
from cqc import load_matrix,gram

def load(path):
    return [json.loads(x) for x in Path(path).read_text(encoding='utf8').splitlines()]
def read(stem):return load('results/'+stem+'.jsonl')
def check(test,msg):
    if not test:raise ValueError(msg)
def key(v):return v['gap']
def main():
    ctx.prec=192
    original=read('gram')
    factors=load('inputs/all-factors.jsonl')
    confirmed=read('confirmed')
    expect=[260814806+3*10**6+k*10**4+500*i+j
            for i in range(6) for k in range(2,7) for j in range(32)]
    for data in [original,factors,confirmed]:
        check([r['seed'] for r in data]==expect,'incomplete or reordered Gram archive')
    maxdiff=max(np.max(abs(gram(load_matrix(b['factor']))-load_matrix(a['rho']))) for a,b in zip(original,factors))
    check(maxdiff<2.e-14,'factor does not match saved state')
    print('largest absolute density entry difference after reconstructing factors',maxdiff)
    bad=[v for v in original if key(v)<0]
    print('Gram runs, success flags, raw negatives, with I < 1e-9, minimum',len(original),sum(v['success'] for v in original),
          len(bad),sum(v['quant']<1e-9 for v in bad),min(map(key,bad)))
    for r in bad:
        if r['quant']>=1e-9:print('other raw negative',r['seed'],r['quant'],r['q'],r['r'])
    scores={r['seed']:arb(r['values'][-1]) for r in confirmed}
    check(all(g>0 for g in scores.values()),'positive enclosures')
    for q,m,b in [(-1,-1,-1),(.003,.001,.04),(.05,.004,.1),(.2,.015,.25)]:
        x=[w for w in original if w['quant']>=q and min(w['q'],w['r'])>=m and min(abs(w['x']),abs(w['z']))>=b]
        v=min(x,key=lambda r:float(scores[r['seed']]))
        be=load_matrix(v['rho']).reshape(2,3,2,3).trace(axis1=0,axis2=2)
        print((q,m,b),len(x),v['seed'],v['rank_cap'],scores[v['seed']],np.linalg.eigvalsh(be)[0])
    sep=[w for w in read('separable') if w['n']==3]
    proof=read('separable-intervals')
    exp=[198201+500*k+100*i+j for k in range(3,7) for i in range(4) for j in range(24)]
    for L in (sep,proof):check([w['seed'] for w in L]==exp,'incomplete separable search')
    check(all(arb(r['gap'])>0 for r in proof),'positive separable enclosures')
    print('separable target runs, lowest by interval midpoint',len(proof),min(proof,key=lambda v:float(arb(v['gap']))))
    for k in range(3,7):
        best=min((r for r in sep if r['k']==k and r['mode']=='strong'),key=key)
        print('strong family',k,best['seed'],key(best))
    for family in ('rays','anchors3','line','gibbs','rare','control5','transverse','powers','reflections'):
        rows=read(family)
        print(family,len(rows),dict(Counter((r.get('n',r.get('c','')),r.get('mode','')) for r in rows)))
    print('control5 raw minimum',min(map(key,read('control5'))))
    print('VERIFIED archived input alignment and tabulations')
if __name__=='__main__':main()
