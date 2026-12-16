"""Search for optimal lifting conditions for one step with required rungs."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from functools import reduce
from pathlib import Path
from collections import Counter
import gzip, json, os, argparse
os.environ['OMP_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
from strip_laws import cut
from gap_strip import states, outside, require


def constraints(level=2,restrict=False):
    def row(p,w=(0,)*4):return list(p)+list(w)
    yield row([1]*4+[-2]*4+[4]*4)  # p+2t
    yield row([1]*4+[1]*3+[-2]*5)
    for k in (1,2):yield row([1]*4+[4-6*s[k] for s in states[4:8]]+[-2]*4)
    for k in range(4):
        w=[4*int((j//2 if k<2 else 2+j%2)==k) for j in range(4)]
        yield row([-3*outside(j)[k] for j in range(12)],w)
    if level>=1:
        for k in range(4):
            w=[4*int((j//2 if k<2 else 2+j%2)==(k^1)) for j in range(4)]
            yield row([3*outside(j)[k]-2 for j in range(12)],w)
    if level>=2:
        for z in (0,1):
            yield row([2-3*(i^j^(z & (mode==0))) for mode,i,j in states],
                      [4*(z^(j//2)^(j%2)) for j in range(4)])
    if level>=3:
        for z in (0,1):
            yield row([3*(mode==0)+6*(mode==2 and (i|j))-3*(i^j^(z&(mode==0)))
                       for mode,i,j in states],[4*(z^(j//2)^(j%2)) for j in range(4)])
    if restrict:yield row([0]*8+[-1]*4)
    for k in (0,1):
        yield row([1]*12,[-2*(j//2 if k==0 else j%2) for j in range(4)])


def enumerate_vertices(R):
    X=[]
    for i,j in product(range(12),range(4)):
        v=tuple(int(k in (i,12+j)) for k in range(16))
        X.append((v,sum((1-z)<<k for k,z in enumerate(v))))
    for k,row in enumerate(R):
        X=cut(X,row,1<<(16+k),14)
    return sorted(x for x,_ in X)


def opts(mode,i,j):
    for amounts in product(range(3),repeat=4):
        n=sum(amounts)
        if n==0 and mode!=2 or n%2!=int(mode==0): continue
        a,b,c,d=amounts
        e=int(mode!=0)
        yield (*amounts, 1+(i^((c+d)%2)^e), 1+(j^((b+d)%2)^e))


def pricing(point):
    rhs=[*point[:12],*[4*x for x in point[12:]],*[4*sum(point[:12])]*2]
    # Search row prices y and edge costs p with sum(v_s y_s) > 4 b p.
    # Every individual pattern must cost at least y_s in scaled units.
    opt=linprog(np.array([-a for a in rhs[:12]]+rhs[12:]),
       A_ub=np.array([[int(k==s) for k in range(12)]+[-3*x for x in q] for s,q in ALL]),
       b_ub=np.zeros(len(ALL)),bounds=[(0,None)]*12+[(0,1)]*6)
    require(opt.success,opt)
    r=[F(float(x)).limit_denominator(10000) for x in opt.x]
    y=[r[16]*4+r[17]*4-q for q in r[:12]]+[4*q for q in r[12:16]]
    d=lcm(*(z.denominator for z in y))
    y=[int(z*d) for z in y]
    g=reduce(gcd,y)
    require(g and all(r[s]<=sum(3*v*u for v,u in zip(q,r[12:])) for s,q in ALL))
    return tuple(z//g for z in y),r[12:]


def solve(x,limit=99):
    active=[j for j,v in enumerate(x[:12]) if v]
    patterns=[(s,q) for s,q in ALL if x[s] and all(not c or w for c,w in zip(q,x[12:])) and
              sum(q[:4]) <= (limit if s>=4 else limit-1)]
    A=np.array([[int(k==s) for k in active]+[3*t for t in q] for s,q in patterns]).T
    m=len(active)
    w=sum(x[:12])
    b=[x[j] for j in active]+[4*z for z in x[12:]]+[4*w]*2
    opt=linprog([sum(q[:4]) for s,q in patterns],A_eq=A[:m],b_eq=b[:m],A_ub=A[m:],b_ub=b[m:])
    if not opt.success:return None
    y=[F(float(z)).limit_denominator(100000) for z in opt.x]
    for j,k in enumerate(b):
        d=sum(int(a)*v for a,v in zip(A[j],y))
        require(d==k if j<m else d<=k)
    D=lcm(*(v.denominator for v in y))
    return [[int(v*D),s,q] for (s,q),v in zip(patterns,y) if v]

ALL=[(i,q) for i,s in enumerate(states) for q in opts(*s)]

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--level',type=int,default=2)
    p.add_argument('--restrict',action='store_true')
    p.add_argument('--output')
    p.add_argument('--limit',type=int,default=99)
    a=p.parse_args()
    R=list(constraints(a.level,a.restrict))
    V=enumerate_vertices(R)
    print('BASE',len(V),flush=True)
    bad=Counter();passed=[]
    for v in V:
        law=solve(v,a.limit)
        if law:
            passed.append([v,law])
        elif a.limit==99:
            r,costs=pricing(v)
            if not bad[r] and len(bad)<16:print('SEP',v,r,','.join(map(str,costs)),flush=True)
            bad[r]+=1
        else:bad[0]+=1
    print('ONE_STEP',len(V),len(passed),'failed',sum(bad.values()),len(bad),
          'terms',sum(len(T) for v,T in passed),
          'peak',max(len(T) for v,T in passed),'mass',max(sum(z[0] for z in T) for v,T in passed))
    if not bad and a.output:
        Path(a.output).write_bytes(gzip.compress(''.join(json.dumps(q,separators=(',',':'))+'\n' for q in passed).encode('ascii'),mtime=0))
