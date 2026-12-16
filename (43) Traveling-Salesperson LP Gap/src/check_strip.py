"""Verify the weighted two- and three-column lifting lemmas with standard Python.

This file uses no code of the LP or double-description programs. It lists
all vertices by signed minors and inspects actual incidences at six vertices.
"""
from functools import lru_cache,reduce
from itertools import combinations,product
from collections import Counter
from math import gcd
from pathlib import Path
import json

def require(x,why):
    if not x: raise ValueError(why)

def outside(i):
    # # external ports of odd parity at each named group
    l,r=(i//2)%2,i%2
    if i<4:return (1-l,l,1-r,r)
    return (l,l,r,r)

def system(d,parity=False):
    # 8 probabilities, 4 weights of each step, 5 nonnegative slacks
    end=4*d+4
    r=3 if d==3 else 1
    s=7 if parity else 5
    A=[[0]*(end+s) for _ in range(r+s)]
    for i in range(8):
        A[0][i]=1
        if d==3:A[1][i]=1
        A[r][i]=1 if i<4 else -2
        for j,c in enumerate(outside(i)):A[r+1+j][i]=-3*c
    for j in range(4):
        A[0][8+j]=-1
        if d==3:
            A[1][12+j]=-1
            A[2][8+j]=j%2;A[2][12+j]=-(j//2)
        A[r+1+j//2][8+j]=4
        A[r+3+j%2][end-4+j]=4
    if parity:
        for i in range(8):
            o=outside(i)
            A[r+5][i]=2 if o[1]==o[3] else -1
            A[r+6][i]=2 if o[1]==o[2] else -1
    for i in range(s):A[r+i][end+i]=-1
    return A

def enumerate_vertices(columns,parity=False):
    A=system(columns,parity)
    n=len(A[0])
    @lru_cache(None)
    def determinant(cols):
        # First len(cols) rows of A, last-row Laplace expansion.
        h=len(cols)
        if h==0:return 1
        r=A[h-1]
        return sum((-1 if (h+i)%2==0 else 1)*r[j]*determinant(cols[:i]+cols[i+1:])
                   for i,j in enumerate(cols) if r[j])
    V=set()
    for cols in combinations(range(n),len(A)+1):
        vals=[];sign=0
        for i,c in enumerate(cols):
            t=determinant(cols[:i]+cols[i+1:])
            if i%2:t=-t
            if sign*t<0:break
            if t:sign=t
            vals.append(abs(t))
        else:
            if not sign:continue
            v=[0]*n
            for c,t in zip(cols,vals):v[c]=t
            d=reduce(gcd,v[:4*columns+4])
            require(d>0,'null probability')
            V.add(tuple(z//d for z in v[:4*columns+4]))
    require(V,'rank')
    determinant.cache_clear()
    return V

def components(edges,n):
    C=[{v} for v in range(n)]
    for u,v in edges:
        B=C[u]|C[v]
        for w in B:C[w]=B
    return len(C[0])==n

def audit(v,terms,d,parity=False):
    require(len(v)==4*d+4 and all(type(c) is int and c>=0 for c in v),'point')
    mass=sum(v[:8])
    require(mass==sum(v[8:12])==sum(v[-4:]),'normalization')
    if d==3:require(v[9]+v[11]==v[14]+v[15],'central balance')
    require(3*sum(v[4:8])<=mass,'central price')
    caps=(v[8]+v[9],v[10]+v[11],v[-4]+v[-2],v[-3]+v[-1])
    for j,b in enumerate(caps):
        require(3*sum(z*outside(i)[j] for i,z in enumerate(v[:8]))<=4*b,'outer port')
    if parity:
        for j in (2,3):
            require(3*sum(v[i] for i in range(8) if outside(i)[1]!=outside(i)[j])<=2*mass,'pair parity')
    proj=Counter();used=Counter();rungs=[0]*d
    for w,s,steps,r in terms:
        require(type(w) is int and w>0 and type(s) is int and 0<=s<8,'term')
        require(len(r)==d and all(type(z) is int and d-2<=z<=2 for z in r),'rungs')
        if parity:require(min(r)>=1,'missing child')
        require(all(type(e) is int and 0<=e<4*(d-1) for e in steps),'edge number')
        if d==3:require(len(steps)==(2 if s<4 else 4) and sum(e<4 for e in steps)*2==len(steps),'step sizes')
        proj[s]+=w
        o=outside(s)
        degree=[o[1],o[0]]+[0]*(2*d-4)+[o[2],o[3]]
        edges=[]
        for j,c in enumerate(r):
            edges.extend([(2*j,2*j+1)]*c);rungs[j]+=w*c
        for e in steps:
            used[e]+=w
            col=2*(e//4)
            edges.append((col+e//2%2,col+3-e%2))
        for a,b in edges:degree[a]+=1;degree[b]+=1
        require(all(z>0 and z%2==0 for z in degree),'parity')
        require(components(edges,2*d),'connectivity')
    M=sum(proj.values())
    require(M>0 and all(mass*proj[j]==M*v[j] for j in range(8)),'boundary law')
    require(all(3*mass*used[j]<=4*M*v[j+8] for j in range(4*(d-1))),'rail loads')
    require(all(3*t<=4*M for t in rungs),'rung loads')
    return M

def check(filename,d,parity=False):
    missing=enumerate_vertices(d,parity)
    print('by signed minors',len(missing))
    V=[];N=peak=largest=0
    with Path(f'cert/{filename}.jsonl').open(encoding='ascii') as file:
        for line in file:
            v,terms=json.loads(line)
            M=audit(v,terms,d,parity)
            missing.remove(tuple(v));V.append(v)
            N+=len(terms);peak=max(peak,len(terms));largest=max(largest,M)
    require(not missing,'missing vertices')
    print('STRIP_OK',filename,'columns',d,'vertices',len(V),'terms',N,'largest support',peak,'largest integer mass',largest)

if __name__=='__main__':
    check('strip2',2)
    check('strip',3)
    check('branch',2,True)
