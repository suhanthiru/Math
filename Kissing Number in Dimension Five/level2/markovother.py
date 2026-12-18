"""Second proof of the extrapolation data for 44-point exclusion.
Use only after the complete upper certificate passes (tomar_alt.py all).
Direct substitution into the summands of the union polynomials, Sturm
bounds for the diagonals, and a symmetry decomposition of the payment matrix.
"""
from fractions import Fraction as Q
from math import comb
from flint import fmpq_mat,fmpq,fmpq_poly
import sys,zipfile
import tomar_alt as T

def rt(x):return fmpq(x.numerator,x.denominator)
def yes(t,*msg):
    if not t:raise ValueError(msg)
def positive(M):
    for i in range(1,len(M)+1):
        yes(fmpq_mat([[rt(x) for x in row[:i]] for row in M[:i]]).det()>0,'eigenblock')
def numbers():
    # S_5 action on the 1+5+10 subset labels. Congruences remove radicals.
    s=Q(946,10);t=Q(13244,10);u=Q(135751,5)
    yes([s,t,u]==[Q(comb(44,j),comb(5,j)) for j in range(2,5)],'multiplicities')
    positive([[1,25,10*s],[25,5*(850+4*s),10*(2*s+3*t)],
              [10*s,10*(2*s+3*t),10*(59000+6*t+3*u)]])
    positive([[850-s,3*(s-t)],[3*(s-t),3*(59000+t-2*u)]])
    yes(59000-2*t+u>0,'disjoint eigenspace')
def main(path,d,upper_x,upper_z):
    numbers()
    delta,x,z=map(Q,(d,upper_x,upper_z))
    with zipfile.ZipFile(T.ARCHIVE) as arc:
        tags={s[6:-4] for s in arc.namelist() if s.startswith('dense_') and s.endswith('.txt')}
        T.load_delta(path,tags)
        h,A,X,Z,D=T.kernel(arc,tags,diagonals=True)
    yes(X.is_constant() and 0<h*Q(int(X.coeffs()[0]),D)<x,'single diagonal')
    poly=[Q(0)]*21
    for ex,v in Z.terms():
        yes(not any(ex[1:]) and ex[0]<=20,'pair diagonal degree')
        poly[int(ex[0])]=h*Q(int(v),D)
    poly[0]-=z
    T.sturm(fmpq_poly([rt(q) for q in poly]))
    # The term from the 10 singleton-empty placements can be
    # discarded since K(empty,x)<0. Slightly round up the other data.
    B=T.UPPER+4250*x+590000*z
    yes(0<h*A<T.UPPER<44 and 0<delta<Q(1,2) and B>0,'range')
    # Exact Taylor expansion at one. If c_j is the coefficient of
    # (t-1)^j, (j+1)(2j+1)c_{j+1}=(400-j^2)c_j.
    t=Q(1);C=Q(0)
    for j in range(20):
        t*=Q(400-j*j,(j+1)*(2*j+1))*8*delta/3
        C+=t
    y=T.UPPER+B*C/2
    yes(y<44,'extension')
    T.out('PASS extrapolation',Q(1,2)+delta,'weighted bound',B,'strict upper below',Q(int(10**12*y)+1,10**12))
if __name__=='__main__':main(*sys.argv[1:])
