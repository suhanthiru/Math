"""Replay the two endpoints in preactivation coordinates with NumPy."""
import csv
from pathlib import Path
import numpy as np

def rows(name):
    with Path(__file__).with_name(name).open() as f:
        return list(csv.DictReader(f))

theta = np.array([[float.fromhex(r['j'+str(j)]) for j in range(64)]
                  for r in rows('boundary_start.csv')])
Y = np.eye(3).repeat(5,axis=0)
for power in (14,120):
    d = 10.**(-power)
    root = np.sqrt(1-d)*np.eye(5)+(np.sqrt(.6+4*d)-np.sqrt(1-d))/5
    X = np.column_stack([np.sqrt(.12)*(Y-1/3),np.kron(np.eye(3),root)])
    p = X @ theta[:18]
    w = theta[18:]
    oldp, oldw = p,w
    target = {(int(r['example']),int(r['column'])):int(r['opened'])
              for r in rows('timing_positive_times.csv') if int(r['power'])==power}
    assert len(target)==105
    first = np.full(p.shape,-1)
    for t in range(max(target.values())+1):
        on = p>0
        if t==1731:
            assert not any(on[k] for k in target)
        if t>1731:
            first[on & (first<0)] = t
        h = np.maximum(p,0)
        z = h @ w.T
        e = np.exp(z-z.max(axis=1,keepdims=True))
        residual = Y-e/e.sum(axis=1,keepdims=True)
        a = (residual @ w)*on
        sums = a.reshape(3,5,64).sum(axis=1)
        other = sums[[1,2,0]] + sums[[2,0,1]]
        grad = a+d*(sums.repeat(5,0)-a)-.04*other.repeat(5,0)
        p,oldp = 1.89944*p-.9*oldp+(.008/15)*grad,p
        w,oldw = 1.89944*w-.9*oldw+(.008/15)*(residual.T@h),w
    assert all(first[k]==v for k,v in target.items())
    print(power, len(target), min(target.values()),max(target.values()))
