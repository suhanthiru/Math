"""Check the displayed integer matrices and the stronger uniform margin."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import re

log = Path(__file__).with_name('check_qc.log').read_text().splitlines()
def matrix(label,n):
    i = log.index(label)+1
    return [list(map(int,s.split())) for s in log[i:i+n]]
Q,D = matrix('Scaled Q',9),matrix('Scaled delta',6)
assert Q == list(map(list,zip(*Q)))
q = 2*sum(Q[i][i] for i in range(9))-sum(Q[i][j] for i,j in product((0,4,8),repeat=2))
assert Fraction(q,2**32)==Fraction(417,2048)
# Treat w and its conjugate as independent variables. The six inputs
# below span the symmetric square by polarization in each argument.
grid=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]
def m(x):
    return [x[i]*x[j] for i in range(3) for j in range(i,3)]
for w,z in product(grid,repeat=2):
    h=sum(a*b for a,b in zip(w,z))
    def p(i,j):return h*(i==j)-w[i]*z[j]
    value=sum(Q[3*i+j][3*k+l]*(2*p(i,k)*p(l,j)-p(i,j)*p(l,k))
              for i,j,k,l in product(range(3),repeat=4))
    assert h*h*q-value==sum(x*d*y for x,row in zip(m(z),D) for d,y in zip(row,m(w)))
assert D==list(map(list,zip(*D)))
a,b,c,d,e,f=[row[i]+sum(abs(x) for j,x in enumerate(row) if i!=j) for i,row in enumerate(D)]
assert a==d<0 and b>0
bound=Fraction(a,2)+Fraction(b,4)
assert max(c,e)<=2*bound and f<=bound
assert -bound/2**32==Fraction(46685191,536870912)>Fraction(1,12)
print('36 independent polynomial evaluations and the uniform margin passed')
