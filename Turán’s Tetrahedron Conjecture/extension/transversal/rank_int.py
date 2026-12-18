"""Independent integer upper bounds on the rank integral via left sums.
The intervals hold by monotonicity, including the unbounded tail for k=1.
Defaults give a second grid and do not require the decimal table in the note.
"""
import thinning as old
from fractions import Fraction as R
from math import ceil
P=R(93,500)
D=10**10
def direct(a,b,k,N=500,J=400):
    lo,hi=R(a,100),R(b,100)
    start=(1-k)/hi
    limit=3*N if k==1 else ceil(N/lo)
    # q, w, D have their physical units. Use u=s/t and bound D/t^2.
    pairs=[(D,0)]
    for n in range(N,limit):
        u=R(n,N)
        smax=R(n+1,N)
        low_cost=1-hi*(R(2,3)+P*smax**3)
        den=max(1-lo*u,(1+hi*smax)/2)
        cost=max(0,u*u-2+max(0,low_cost)/den)
        pairs.append((int(D*smax),int(k*cost*D**2)))
    if k==1:pairs.append((3*D,7*D*D))
    dv=(R(limit,N)-start)/J
    total=0
    for j in range(J):
        left=int(D*(start+j*dv))
        total+=max(max(0,r-left)**2-c for r,c in pairs)
    ratio=dv*total/(D*D*k*k)+(0 if k==1 else P*(1-k)/lo**3)
    assert ratio<R(197,300)
    return ceil(10**6*ratio)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for a,b,k in [(0,25,1),(25,35,1),(35,42,1),(42,46,1)]+[(i,i+1,R(4,5)) for i in range(46,54)]:
        print(a,b,direct(a,b,R(k)),flush=True)
    old.charges()
    for pair in [((1,1,1),(2,1)),((2,3,4),(5,4)),((4,5),(3,3,3)),((7,2),(2,1,5))]:
        old.finite(*pair)
