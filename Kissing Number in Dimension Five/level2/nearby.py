"""Evaluate the contact deficit and three local energies by integer arithmetic.
Möbius inversion on small subsets handles both fixed and unrestricted tables.
"""
from itertools import combinations
from math import comb
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import numpy as np
import gzip,json,sys

def data(p):
    if p.suffix=='.gz':
        A=json.loads(gzip.decompress(p.read_bytes()))
        D=1<<A['Q'];N=A['Nnum']
        for k,e,v in A['atoms']:yield k,e,v,D,N
    else:
        f=np.load(p,allow_pickle=False)
        X=f['x4'];w=f['w'];N=f['N'].item()
        if N!=43 or X.shape!=(len(w),6) or X.dtype!=np.float64 or w.dtype!=np.float64:raise ValueError('data')
        D=max(float(x).as_integer_ratio()[1] for x in X.flat)
        Z=max(float(x).as_integer_ratio()[1] for x in w)
        V=[int(float(v)*Z) for v in w]
        # Fixed-size lower-face coefficients are handled separately here.
        for e,v in zip(X,V):
            yield -4,[int(x*D) for x in e],v,D,N

def evaluate(p,M=14,r=Q(31249,62500)):
    print('source',p.name,sha256(p.read_bytes()).hexdigest())
    totals=[0]*4
    wt=0
    for k,e,v,D,N in data(p):
        if k==1:continue
        if v<0:raise ValueError('negative mass')
        wt+=v
        n=abs(k)
        G=[[D]*n for _ in range(n)]
        for (i,j),t in zip(combinations(range(n),2),e):G[i][j]=G[j][i]=t
        for j in range(2,n+1):
            if k>0:
                h=v*(-1)**(n-j)
            else:
                # choose(n-1,3)/4 times [1/C(n-2,2)-2/(n-3)+1,1/(n-3)-1,1].
                h=v*[(N-3)*(N-4),-(N-2)*(N-4),(N-2)*(N-3)][j-2]
            for S in combinations(range(n),j):
                norms=D*(j-1)+2*sum(G[i][l] for i,l in combinations(S,2))
                for x in S:
                    a=sum(G[x][u] for u in S)-D
                    b=norms-2*a
                    c=sum(G[x][u]*r.denominator>=r.numerator*D for u in S)-1
                    z=h*(M-c)
                    totals[0]+=h*c
                    totals[1]+=z*a*a
                    totals[2]+=z*(D*b-a*a)
                    totals[3]+=z*c*c
    if k<0:scale=Q(comb(N,4),N*(N-2)*(N-3)*wt)
    else:scale=Q(1,N)
    results=[v*scale/(D**2 if i in (1,2) else 1) for i,v in enumerate(totals)]
    for name,a in zip(['count','scalar','projected','contact'],results):
        print(name,a,'~',float(a),flush=True)
    return results

if __name__=='__main__':
    for file in sys.argv[1:]:
        p=Path(file)
        w=evaluate(p)
        if p.name=='g1420c.npz' and w[2]!=-Q(11175964463835211361440146485,2664170274975739074987491328):raise ArithmeticError('control 20')
        if p.name=='g1422c.npz' and w[2]!=-Q(2689049515722571679848317161,2331148990603771743601721344):raise ArithmeticError('control 22')
