"""Retain actual factors for high-precision rechecking.
Reconstruct them from the stored densities by principal square root in binary64.
Sign claims refer to the new, precisely specified Gram states. No clipping
of the positive eigenvalues of these reconstructed states in the checker.
"""
from cqc import *
import json
def main():
    a=[json.loads(l) for l in open('results/gram.jsonl')]
    for name,mode,quant,readout in [('balanced','both',.003,.001),('biased','biased',.05,.004),
            ('strong','strong',.2,.015),('roundoff','free',-1.,-1.)]:
        rows=[h for h in a if h['method']==mode and h['quant']>=quant and min(h['q'],h['r'])>=readout]
        t=min(rows,key=lambda r:r['gap'])
        w,u=np.linalg.eigh(load_matrix(t['rho']))
        W=u*np.sqrt(w.clip(0.))
        # exact decimal roundtrip factor
        d=dict(name=name,source_seed=t['seed'],source_mode=mode,source_gap=t['gap'],
               factor=save_matrix(W))
        print(name,t['seed'],t['gap'],info(gram(W)))
        with open('inputs/'+name+'.json','w') as f:json.dump(d,f,indent=2)
if __name__=='__main__':main()
