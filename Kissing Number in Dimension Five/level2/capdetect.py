"""Test a signed polynomial h whose sum about each vertex is nonnegative.
Mean constraint follows from cap occupancy bounds on sorted distances.
"""
import numpy as np
from scipy.optimize import linprog
from numpy.polynomial import Chebyshev,Polynomial
from projection import table,scalar
from energyexact import moments
import sys
from atoms import BASE

def search(M,case=0,n=1500):
    # t in ascending order. Relax the lower and upper rank bounds on t.
    low=[-1,-222/256,-210/256,-203/256,-199/256]+[-182/256]*37
    if case==0:hi=[.5]*42
    else:
        # Additional cap constraints from verified polynomial LP tests.
        bands=[(15,255/512),(16,121/256),(17,114/256),(19,104/256),(20,96/256),(21,80/256),(22,70/256),(23,.25)]
        hi=sorted([min([b for j,b in bands if j<k]+[.5]) for k in range(1,43)])
        if case==2:
            lo=[(1,-222/256),(2,-210/256),(3,-203/256),(4,-199/256),(5,-182/256),
                (8,-176/256),(10,-164/256),(11,-155/256),(13,-144/256),(15,-.5)]
            low=[max([b for j,b in lo if j<k]+[-1]) for k in range(1,43)]
    I=list(zip(low,hi))
    groups=sorted(set(I))
    sizes=[I.count(x) for x in groups]
    z=np.linspace(np.array([a for a,b in groups]),np.array([b for a,b in groups]),n).T
    D=len(M)-1
    U=np.polynomial.chebyshev.chebvander((4*z.ravel()+1)/3,D)
    V=np.repeat(np.eye(len(groups)),n,axis=0)
    A=np.column_stack([-U,V])
    poly=[Chebyshev.basis(k,domain=[-1,.5]).convert(kind=Polynomial).coef for k in range(D+1)]
    costs=[np.dot(np.array(M[:len(p)],float),p) for p in poly]
    for d in range(1,D+1):
        P=np.column_stack([-U[:,:d+1],V])
        R=linprog(np.r_[costs[:d+1],np.zeros(len(groups))],A_ub=P,b_ub=np.zeros(len(P)),
             A_eq=np.array([[0.]*(d+1)+sizes]),b_eq=[0.],
             bounds=[(-1,1)]*(d+1)+[(None,None)]*len(groups),method='highs')
        if not R.success:raise ValueError(R.message)
        if R.fun<-1.e-4:
            H=Chebyshev(R.x[:d+1],domain=[-1,.5]).convert(kind=Polynomial)
            print('case',case,'degree',d,'value',R.fun,'coeff',np.round(H.coef,4),'normalized',np.round(H.coef/np.max(np.abs(H.coef)),4))
            return

def main(path):
    H=table(path)
    V=scalar(*H[1:],d=9)
    E=moments(path,1,d=9)[0]
    for name,Z in [('projected',V),('centroid',E)]:
        print(name,np.round(np.array(Z,float),6))
        for k in range(3):search(Z,k,n=400)
if __name__=='__main__':main(sys.argv[1])
