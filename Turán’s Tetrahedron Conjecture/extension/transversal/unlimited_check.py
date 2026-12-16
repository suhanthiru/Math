"""Second proof of the scalar inequality for arbitrary disjoint blocks.
Standard-library integer bounds. The grid, tail cutoff, endpoint estimates
and treatment of radicals differ from unlimited.cpp.
"""
from math import isqrt
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError('assertions are required')
N=2**13
CUT=3*N
PREC=10**9
stats=Counter()
def rootlower(x,y):
    # Return a lower bound on (sqrt(x)-sqrt(y))_+^2.
    z=isqrt(x*PREC*PREC)-isqrt(y*PREC*PREC)-1
    return max(z,0)**2//(PREC*PREC)
def passes(b,tail):
    (a,A),(d,D),(u,U),(r,R),(v,V)=b
    # For the tail A denotes the lower edge of the unbounded interval.
    if not tail and (100*v>51*A or u>A+D):
        stats['infeasible']+=1
        return True
    lo=max(a,u-D,-(-100*v//51))
    m=R if tail else min(R,A)
    p=0 if tail else v*v*PREC//(A*A)
    zmin=max(r,d+u,0 if tail else r**3//(A*A))
    # Bound the coefficient of r^3 by its constant and variable parts
    # separately. All divisions in a lower estimate are floored.
    x=(7*r**3+18*u**3)//100
    x+=r**3*p//(4*PREC)
    if m and not tail:
        x+=(-93*R**3*max(0,m-max(0,lo+d-U)))//(500*m)
    x+=(d-U)*(V if d<U else v)**2 + 5*v**3//9
    if D<=0:
        x+=max(0,3*lo+d)*D**2//3-D*r**2
        if m:x+=r**4//(4*m)
    else:
        assert d>=0
        x+=d**3//3+max(0,lo-R)*d**2
        if m:x+=max(0,r*r-2*m*D)**2//(4*m)
    if x>0:return True
    y=-(-R**3*(2*PREC-p)//(4*PREC))
    return x+rootlower(v*v*zmin,y)>0
def cover(box,tail):
    todo=[box]
    count=leaf=0
    while todo:
        b=todo.pop();count+=1
        if passes(b,tail):
            leaf+=1
            continue
        # Bisect a widest interval, preferring the last tied coordinate.
        k=max(range(int(tail),5),key=lambda j:(b[j][1]-b[j][0],j))
        a,A=b[k]
        m=(a+A)//2
        assert a<m<A,(b,tail)
        todo.extend((b[:k]+(t,)+b[k+1:]) for t in ((a,m),(m,A)))
    assert 2*leaf==count+1
    stats['closed']+=leaf
    stats['nodes']+=count
    return count
def main():
    for tail,negative in product((True,False),repeat=2):
        a=(CUT,CUT) if tail else (0,CUT)
        d=(-N,0) if negative else (0,N)
        row=[]
        for j in (1,2,3,4):
            box=[a,d]+[(0,N)]*3
            z=-N if j==1 and negative else N
            box[j]=(z,z)
            row.append(cover(tuple(box),tail))
        print('unbounded',tail,'negative',negative,'nodes',row,flush=True)
    print('all scalar boxes passed',sorted(stats.items()))
if __name__=='__main__':main()
