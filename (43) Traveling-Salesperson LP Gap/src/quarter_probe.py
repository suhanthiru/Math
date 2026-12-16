"""Study the possible three-dimensional couplings for four labels."""
import numpy as np
from scipy.optimize import linprog
from itertools import product, permutations
from collections import Counter
import os

Q = range(4)
D = np.array([[2,1,0,0],[1,0,1,1],[0,1,1,1],[0,1,1,1]])
P = np.ones((4,4),int)-np.eye(4,dtype=int)
A = np.vstack([np.array([[int(z[i]==a and z[j]==b) for z in product(Q,repeat=3)]
                         for a,b in product(Q,repeat=2)]) for i,j in [(0,1),(1,2),(2,0)]])
def joint(x,y,z):
    rhs=np.stack((x,y,z)).reshape(-1)
    return linprog(np.zeros(64),A_eq=A,b_eq=rhs,method='highs')
def move(i):
    return [i,i^1,i^2,i^3]
def types(i,j):
    return 0 if i==j else 1 if i==j^1 else 2
def test(D,P):
    # D number 1,2 or 3. Canonical positions.
    c=Counter();fails=[]
    for a,b,d in product(Q,repeat=3):
        if 3 in [a,b,d]:continue
        opt=joint(D,D[move(b),:],D[move(d),:][:,move(a)])
        t=tuple(sorted([a,b,d]))
        c[3,t,opt.success]+=1
        if not opt.success:fails.append([3,(a,b,d)])
    for b in range(3):
        for p in permutations(Q):
            opt=joint(D,D[move(b),:],P[list(p),:])
            c[2,(b,types(p[0],0)),opt.success]+=1
            if not opt.success:fails.append([2,(b,p)])
    print('cases',sorted(c.items()),'failed',len(fails),fails[:40],flush=True)
if __name__=='__main__':test(D,P)
