"""Independent exact coordinate/Gram certificate verifier. No numerical libraries."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json, sys

def need(test, what):
    if not test:
        raise ValueError(what)

def read_matrix(rows, cols):
    need(isinstance(rows,list) and rows, "nonempty matrix expected")
    need(all(isinstance(row,list) and len(row)==cols for row in rows), "bad shape")
    return [[rational(x) for x in row] for row in rows]

def rational(x):
    need(type(x) in (int,str), "use integers or quoted fractions")
    return Q(x)

def check(obj, minimum=1):
    if set(obj)=={'rows','norm2'}:
        rows=read_matrix(obj['rows'],5)
        s=rational(obj['norm2'])
        need(s>0, "bad scale")
        G=[[sum(map(lambda x,y:x*y, a,b))/s for b in rows] for a in rows]
    else:
        need(set(obj)=={'gram'}, "expected gram or rows and norm2")
        G=read_matrix(obj['gram'],len(obj['gram']))
    n=len(G)
    need(n>=minimum, "too few points")
    hist=Counter()
    for i in range(n):
        need(G[i][i]==1, ("unit norm",i))
        for j in range(i):
            need(G[i][j]==G[j][i],("asymmetry",i,j))
            need(2*G[i][j]<=1,("angle",i,j,G[i][j]))
            hist[G[i][j]]+=1
    # Congruence elimination. A zero pivot on a PSD matrix requires a zero row.
    rank=0
    for i in range(n):
        d=G[i][i]
        need(d>=0,("negative pivot",i,d))
        if d==0:
            need(not any(G[i][i:]),("zero pivot with nonzero row",i))
            continue
        rank+=1
        need(rank<=5, "rank above five")
        for j in range(i+1,n):
            if not G[i][j]: continue
            c=G[i][j]/d
            for k in range(j,n):
                G[j][k]-=c*G[i][k]
    return n,rank,dict(sorted(hist.items()))

def load(path):
    return json.loads(Path(path).read_text(encoding='utf-8-sig'))

def tests():
    bad=[[[2]], [[1,1],[1,1]], [[1,0],[-1,1]], [[1,-2],[-2,1]],
         [[1,-1,0],[-1,1,"1/3"],[0,"1/3",1]],
         [[int(i==j) for i in range(6)] for j in range(6)]]
    for m in bad:
        try: check({'gram':m})
        except ValueError: continue
        raise RuntimeError("accepted invalid Gram")
    need(check({'gram':[[1,-1,0],[-1,1,0],[0,0,1]]})[1]==2, "zero pivot")
    for name,h in dict(D5=[20,0,0,240,0,0,280,0,240], L5=[12,0,32,192,0,32,272,0,240],
                       Q5=[10,30,0,180,60,0,250,10,240], R5=[6,30,20,144,60,28,242,10,240]).items():
        data=load(Path(__file__).parent/'controls'/(name+'.json'))
        n,r,dist=check(data)
        ts=map(Q,'-1 -4/5 -3/4 -1/2 -3/10 -1/4 0 1/5 1/2'.split())
        need((n,r,dist)==(40,5,{t:k for t,k in zip(ts,h) if k}), name)
        print(name,n,'rank',r,'pairs', {str(t):v for t,v in dist.items()})

if __name__=='__main__':
    if len(sys.argv)==1: tests()
    else: print(check(load(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 1))
