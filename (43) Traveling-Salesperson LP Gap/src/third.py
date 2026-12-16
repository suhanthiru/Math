"""Generate the two three-way tables for each type of tripled triangle.
All pair coordinates below are counts on a common denominator 45.
"""
from itertools import product
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from pathlib import Path
import json

S=[[6,2,2],[2,4,4],[2,4,4]]
# 0,1,2 mean the pair omitting that label. 3 means the empty parity mask.
P=[[1,0,0,1],[0,0,0,2],[0,0,0,2],[1,2,2,4]]


def change(k,swap):
    return (1-k) if swap and k<2 else k


def solve(flags,M):
    n=len(M)
    choices=list(product(range(n),repeat=3))
    A=[];b=[]
    for j in range(3):
        for a,c in product(range(n),repeat=2):
            A.append([int(u[j]==a and u[(j+1)%3]==c) for u in choices])
            b.append(M[a][change(c,flags[(j+1)%3])])
    opt=milp(np.zeros(len(choices)),integrality=1,constraints=LinearConstraint(A,b,b),
             bounds=Bounds(0,np.inf))
    if not opt.success: raise RuntimeError(opt.message)
    w=np.rint(opt.x).astype(int)
    if min(w)<0 or not np.array_equal(np.asarray(A)@w,b): raise ArithmeticError
    return [100*a+10*b+c for i,(a,b,c) in enumerate(choices) for _ in range(w[i])]


def make():
    return [solve([j<k for j in range(3)],S)+solve([j<k for j in range(3)],P) for k in range(4)]

if __name__=='__main__':
    values=make()
    for k,v in enumerate(values):
        print(k,' '.join(f'{x:03d}' for x in v[:30]),'|',' '.join(f'{x:03d}' for x in v[30:]))
    Path('cert/third.json').write_text(json.dumps(values)+'\n',encoding='ascii')
