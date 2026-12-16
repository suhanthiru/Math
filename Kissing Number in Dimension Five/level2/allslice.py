"""Test the disintegrated scores for *all* nonnegative edge functions.

For free-size data this checks the signed mass of the square functional
at every edge angle by two independent expressions. For fixed size
it uses the induced pair and triple marginals of a quadruple list.
All inequalities are exact integer comparisons.
"""
from pathlib import Path
import itertools as it
import sys, gzip, json, hashlib
from fractions import Fraction as Q
from collections import defaultdict
from math import comb,prod

def insist(a,b):
    if not a:raise ArithmeticError(b)
def angles(X,k,D):
    E=list(it.combinations(range(k),2))
    G=[[D]*k for i in range(k)]
    for (i,j),h in zip(E,X):
        insist(-D<=h<=D//2,'angle out of range')
        G[i][j]=G[j][i]=h
    for i,j in E:
        rest=[p for p in range(k) if p!=i and p!=j]
        yield G[i][j],[G[i][a]-G[j][a] for a in rest]

def fixed(X,w,N,D):
    edge=defaultdict(int);alt=defaultdict(int)
    E=list(it.combinations(range(4),2))
    for A,b in zip(X,w):
        for t,(a,c) in angles(A,4,D):
            edge[t]+=b*(a*a+c*c+2*(N-3)*a*c)
        # Mobius inversion on all subsets containing this edge.
        for S in [(0,1,2,3),*it.combinations(range(4),3)]:
            V=1 if len(S)==3 else 0
            mult=(4-N) if V else (N-3)
            G=[[D]*4 for i in range(4)]
            for (i,j),p in zip(E,A):G[i][j]=G[j][i]=p
            r={i:sum(G[i][j] for j in S) for i in S}
            for i,j in it.combinations(S,2):
                alt[G[i][j]]+=mult*b*(r[i]-r[j])**2
    insist(edge==alt,'inclusion exclusion comparison')
    return edge, Q(comb(N,4),sum(w)*(N-3)*D*D)

def readfix(path):
    import numpy as np
    def lift(X):
        den=max(float(a).as_integer_ratio()[1] for a in X.flat)
        return den,[int(float(a)*den) for a in X.flat]
    a=np.load(path,allow_pickle=False)
    N=a['N'].item()
    insist(type(N) is int and N>=4,'N')
    Z,w=lift(a['w']);D,rows=lift(a['x4'])
    insist(min(w)>=0 and sum(w)>0 and len(rows)==6*len(w),'fixed input')
    return [rows[i:i+6] for i in range(0,len(rows),6)],w,N,D

def var(path):
    from standalone import tally
    W=json.loads(gzip.decompress(Path(path).read_bytes()))
    alt,D,den=tally(W)
    edge=defaultdict(int)
    for k,x,b in W['atoms']:
        for t,y in angles(x,k,D):
            if len(y)==1:edge[t]+=b*y[0]**2
            if len(y)==2:edge[t]+=b*2*y[0]*y[1]
    keys=set(alt)|set(edge)
    insist(all(edge[h]==alt[h] for h in keys),'inclusion exclusion')
    Wgt=Q(W['Nnum'],2**W['ZQ'])
    print('free-size singleton',Wgt,'=',float(Wgt))
    insist(Wgt>=43,'singleton below target')
    return edge,Q(1,den),D

def verify(path):
    print('file sha256',hashlib.sha256(Path(path).read_bytes()).hexdigest(),flush=True)
    if path.endswith('.npz'):
        X,w,N,D=readfix(path)
        insist(N==43,'target count')
        edge,f=fixed(X,w,N,D)
    else:edge,f,D=var(path)
    mu,t=min((p,t) for t,p in edge.items())
    print('distinct',len(edge),'positive',sum(p>0 for p in edge.values()),
          'minimum',mu*f,'at',Q(t,D),'max',float(max(edge.values())*f))
    print('total',float(f*sum(edge.values())))
    insist(mu>=0,'some root angles have a negative coefficient')
    print('PASS unrestricted nonnegative edge weights')
if __name__=='__main__':verify(sys.argv[1])
