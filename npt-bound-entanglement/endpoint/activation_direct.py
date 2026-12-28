from fractions import Fraction as F
from itertools import product
import numpy as np
# Units of 1/90 before multiplying by 125/146.
Y=np.eye(81,dtype=int)*73
for a,b,j,k in product(range(2),range(2),range(3),range(3)):
    col=(3*a+j)*9+3*b+k
    Y[col,col]=93
for a,b,j,k in product(range(2),range(2),range(3),range(3)):
    col=(3*a+j)*9+3*b+k
    Y[(3*b+j)*9+3*a+k,col]-=45
    Y[(3*b+k)*9+3*a+j,col]+=15
Y=Y.reshape(9,9,9,9)
scale=F(125,146*90)
for i in range(2):
    assert np.array_equal(Y.trace(axis1=i,axis2=i+2)*scale,np.eye(9,dtype=int)*F(25,4))
assert np.linalg.eigvalsh(Y.transpose(0,3,2,1).reshape(81,81))[0]>2.99
total=0
for a,b,i,j,k,l in product(range(2),range(2),range(3),range(3),range(3),range(3)):
    total+=int(Y[3*a+i,3*b+l,3*b+k,3*a+j])*(2*(i==k and j==l)-(i==j and k==l))
assert total*scale/2==F(-125,292)
print('Both marginals, positive partial transpose and exact witness verified',total*scale/2)
