"""Numerical exploration for rooted two-point extension square cuts."""
import itertools
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.chebyshev import chebvander

data = json.loads(Path(__file__).with_name('witness_16_16.json').read_bytes())
def prepare(k,d):
    rows = [(*u,z) for m,u,z in data['atoms'] if m==k]
    x = np.array(rows, float)
    z = x[:,-1]/data['Nnum']
    t = x[:,:-1]/2**data['Q']
    e = list(itertools.combinations(range(k),2))
    coords = []
    for i,j in itertools.permutations(range(k),2):
        others = [a for a in range(k) if a!=i and a!=j]
        row = [e.index(tuple(sorted((i,b)))) for b in [j]+others]
        coords.append(t[:,row])
    te = np.concatenate(coords,axis=0)
    return np.tile(z,len(coords)), te[:,0], [chebvander((4*col+1)/3,d) for col in te[:,1:].T]

def assemble(m,d):
    A = np.zeros((m+1,d+2,d+2))
    for k in range(2,5):
        z,t,rest = prepare(k,d)
        for h in range(m+1):
            w = z*((1+4*t)/3)**h
            if k==2:
                A[h,0,0] = w.sum()
            elif k==3:
                g, = rest
                A[h,0,1:] = A[h,1:,0] = w @ g
                A[h,1:,1:] = g.T @ (w[:,None]*g)
            else:
                g,r = rest
                A[h,1:,1:] += g.T @ (w[:,None]*r) + r.T @ (w[:,None]*g)
    return A

if __name__=='__main__':
    A = assemble(8,9)
    for m in range(9):
        for d in range(10):
            if m+2*d>20:
                continue
            B = A[m,:d+2,:d+2]
            eig,U = np.linalg.eigh(B if m%2==0 else B+A[m-1,:d+2,:d+2])
            if eig[0] < -1e-9:
                print(m,d,eig[0],np.round(U[:,0],5))
                break

