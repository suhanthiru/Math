"""Exact independent Haar projection tests for extra angular blocks.

The leading component is computed using an extraction formula. A matrix
of Haar moments on the Stiefel manifold tests all lower-degree monomials
of the possible row and column parities. All linear algebra is integer.
"""
from highzones import degree,check
from rezones import lower_tests,top,moment
from flint import fmpz_mat
from math import lcm
from itertools import product
import sys,time

def verify(d,batch=84):
    started=time.monotonic()
    cols=[];support=set()
    for key,P in degree(d):
        a,b,i,j=key
        check(top(a-b,b,i,j)=={s:v for s,v in P.items() if sum(s)>=d},'highest-degree term')
        for (w,x,y,z),v in P.items():
            check(w+y<=a-i and x+z<=b+i and w+x<=a-j and y+z<=b+j,'bounds')
            check((w+y+d)%2==(x+z)%2==(y+z)%2==(w+x+d)%2==0,'parity')
            if i==j:check(P[w,y,x,z]==v,'transpose')
        den=lcm(*(x.denominator for x in P.values()))
        cols.append({e:int(v*den) for e,v in P.items()})
        support.update(P)
    mon=sorted(support)
    tests=lower_tests(d)
    # Integral of a product vanishes unless every exponent has the same parity.
    raw={}
    for e in (0,1):
        m=d-1-2*e
        for a in range(m+1):
            for b in range(m+1-a):
                for c in range(m+1-a-b):
                    for f in range(m+1-a-b-c):
                        v=2*a+e,2*b+e,2*c+e,2*f+e
                        raw[v]=moment(*v)
    L=lcm(*(v.denominator for v in raw.values()))
    M={v:int(c*L) for v,c in raw.items()}
    B=fmpz_mat([[h.get(s,0) for h in cols] for s in mon])
    print('Haar test',d,'sizes',len(tests),len(mon),len(cols),'moment denominator',L,flush=True)
    for i in range(0,len(tests),batch):
        rows=[]
        for a,b,c,f in tests[i:i+batch]:
            row=[M[a+w,b+x,c+y,f+z] for w,x,y,z in mon]
            rows.append(row)
        R=fmpz_mat(rows)*B
        check(R==fmpz_mat(len(rows),len(cols)),('nonzero Haar projection',i))
    print('PASS angular degree',d,'lower moments',len(tests)*len(cols),
          'seconds',round(time.monotonic()-started,2),flush=True)
if __name__=='__main__':
    for m in range(int(sys.argv[1]),int(sys.argv[2])+1):verify(m)
