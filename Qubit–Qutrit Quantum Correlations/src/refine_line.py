"""Repeat the six lowest line quadratures with increasingly fine rules."""
from line_tests import sample,tests
import json
import numpy as np
if __name__=='__main__':
    data=[json.loads(x) for x in open('results/line.jsonl')]
    for row in sorted(data,key=lambda d:d['entropy_margin'])[:6]:
        args=sample(row['seed'],row['n'])
        _,b,w,_=args
        scores=[tests(*args,n=k)['entropy_margin'] for k in [90,180,360,720]]
        print(row['seed'],row['n'],np.linalg.norm(w@b-b@w),scores)
        if abs(scores[-1])>1.e-10:raise ArithmeticError('refine quadrature')
