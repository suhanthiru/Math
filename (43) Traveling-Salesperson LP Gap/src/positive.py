"""A positive integer metric close to 4/3, specified exactly in linear space.

Store the full support and tour. The distance function is the shortest
path metric on the three length-h unit paths with the two end triangles
of cost two. The formula and all-order lower bound are in the sparse note.
"""
from pathlib import Path
from itertools import combinations
import json,gzip,sys,heapq
from fractions import Fraction as F

def require(q):
    if not q:raise ValueError('positive example')

def make(h):
    q=h+1;n=3*q
    E=[[i*q+j,i*q+j+1,2,1] for i in range(3) for j in range(h)]
    E.extend([i*q+s,j*q+s,1,2] for i,j in combinations(range(3),2) for s in (0,h))
    tour=[q,0]+list(range(2*q,n))+list(range(h,0,-1))+list(range(2*q-1,q,-1))
    return dict(h=h,n=n,columns=['u','v','twice_x','length'],support=E,tour=tour,
                metric='shortest paths on support',twice_dual_singleton=1,twice_dual_arm=1,
                lp=3*h+6,minimum=4*h+6,gap=str(F(4*h+6,3*h+6)))

def check(r):
    h,n=r['h'],r['n'];q=h+1
    require(h>=1 and n==3*q)
    def d(a,b):
        u,i=divmod(a,q);v,j=divmod(b,q)
        if u==v:return abs(i-j)
        return 2+min(i+j,2*h-i-j)
    deg=[0]*n;G=[{} for _ in range(n)];cost=0
    for u,v,x,z in r['support']:
        require(0<=u<v<n and d(u,v)==z and v not in G[u] and z>0)
        if u//q==v//q:require(v==u+1 and x==2)
        else:require(u%q==v%q and u%q in (0,h) and x==1)
        G[u][v]=G[v][u]=z
        deg[u]+=x;deg[v]+=x;cost+=x*z
    require(deg==[4]*n and cost==2*(3*h+6))
    require(r['twice_dual_singleton']==r['twice_dual_arm']==1)
    require(n+3==r['lp']==3*h+6)
    for u in sorted({j+t*q for j in [0,h,h//2,h//3] for t in range(3)}):
        D=[100*n]*n;D[u]=0;Q=[(0,u)]
        while Q:
            a,v=heapq.heappop(Q)
            if D[v]<a:continue
            for w,z in G[v].items():
                if D[w]>a+z:
                    D[w]=a+z;heapq.heappush(Q,(D[w],w))
        require(all(d(u,v)==D[v] for v in range(n)))
    T=r['tour']
    require(sorted(T)==list(range(n)))
    require(sum(map(d,T,T[1:]+T[:1]))==r['minimum']==4*h+6)
    require(F(r['gap'])==F(r['minimum'],r['lp']))
    print('POSITIVE_OK n',n,'edges',len(r['support']),'LP',r['lp'],'tour',r['minimum'],
          'gap',r['gap'],'deficit',F(4,3)-F(r['gap']))

if __name__=='__main__':
    p=Path('cert/positive_30003.json.gz')
    if '--check' not in sys.argv:
        with p.open('wb') as f,gzip.GzipFile(fileobj=f,filename='',mtime=0,mode='wb') as out:
            out.write(json.dumps(make(10000),separators=(',',':')).encode('ascii'))
    with gzip.open(p,'rb') as f:check(json.load(f))
