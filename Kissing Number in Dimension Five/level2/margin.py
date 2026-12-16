"""Extract uniform residual budgets from two constant squares.

The full residuals and the singleton and pair checks are performed by
tomar.py. The short standalone run below only verifies the two reserves.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import zipfile
from tomar import DEFAULT,matrix,polyfile,square_weights,one,must,positive_rows,precondition
RESERVE={3:('sos3_1_1',30),4:('sos4_1_5',33)}
ETA=Q(1,2**40)

def reserve(z,k):
    tag,b=RESERVE[k]
    F,d=matrix(z,tag,False)
    # In these two blocks there is a single vector with weight one.
    [(e,q,V)]=list(polyfile(z,k,tag,square_weights(k)))
    must(e==one() and len(V)==len(F) and set(V[0])=={(0,)*6}
         and V[0][(0,)*6]**2==q,'unexpected constant term')
    F[0][0]-=d<<(256-b)
    if not precondition(F):positive_rows(F)
    print('strict positive remainder after removing 2^-%d from'%b,tag,flush=True)
    return Q(1,1<<b)

def bound(k):
    # On each interval bound the three factors separately.
    def peak(a,b):
        return (1-2*a)*max(abs(a),abs(b))**4*max(abs(3+4*a),abs(3+4*b))**2
    weights=[peak(Q(a,2),Q(a+1,2)) for a in (-2,-1,0)]
    must(max(weights)==3,'h0')
    return max(weights)*Q(9,4)*comb(k,2)*(1 if k==3 else 2)

def strict(z,scale,errs):
    must(int(z.read('rounding.txt'))==256,'scale')
    for k in [3,4]:
        r=reserve(z,k)
        b=bound(k)
        g=scale*(r-errs[k-1])-ETA*b
        must(g>0,'strict inequality',k)
        print('verified margin after degree-nine term',k,float(g))
if __name__=='__main__':
    with zipfile.ZipFile(DEFAULT) as z:
        for k in RESERVE:
            print('reserve',k,reserve(z,k),'absolute bound',bound(k))
