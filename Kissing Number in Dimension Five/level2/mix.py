"""Combine an exact primal witness with genuine codes, using rational coefficients.
The cone of feasible moment data is convex. A code reaches the cone by the kernel theorem.
"""
from edge import *
from collections import Counter
from hashlib import sha256
def real(name,delete,deg=18):
    rows=json.loads((BASE.parent/'controls'/(name+'.json')).read_text())
    P=[x for i,x in enumerate(rows['rows']) if i not in delete]
    norm=rows['norm2']
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    n=len(P)
    if norm!=200 or any(len(x)!=5 or any(type(u)!=int for u in x) or dot(x,x)!=norm for x in P):raise ValueError('unit sphere')
    G=[[dot(x,y) for y in P] for x in P]
    s=list(map(sum,G))
    mass=Counter()
    for i,j in combinations(range(n),2):
        if 2*G[i][j]>norm:raise ValueError('angle')
        mass[G[i][j]]+=(s[i]-s[j])**2
    return n,[Q(sum(k**i*v for k,v in mass.items()),norm**(2+i)) for i in range(deg+1)]
def combine(m,N,cases,d,target):
    # cases: (coefficient, code, deleted indices)
    a=1+sum(t for t,_,_ in cases)
    m=m[:d+1]
    for t,name,dele in cases:
        if t<0:raise ValueError('mixture')
        n,r=real(name,dele,d)
        m=[x+t*y for x,y in zip(m,r)]
        N+=n*t
    N/=a
    m=[v/a for v in m]
    print('mix',cases,'degree',d,'N',N,float(N))
    print('pivots',[[float(v) for v in pivots(B)] for B in matrices(m,d)])
    if N<=Q(target) or not good(m,d):raise ArithmeticError('not proved')
    print('PASS all h of degree <=',d,'floor >',target)
    return m,N
if __name__=='__main__':
    name=sys.argv[1] if len(sys.argv)>1 else '1418'
    xs,w=read(name)
    m=moment(xs,w,11)
    N=Q.from_float(w[0])
    show(name,m)
    # Four deleted rows are -10*(e_1+e_j), 2<=j<=5.
    combine(m,N,[(Q(1,160),'Q5',[0,3,6,9])],7,'43.5115')
    combine(m,N,[(Q(1,18),'Q5',[0,3,6,9])],9,'43.1606')
