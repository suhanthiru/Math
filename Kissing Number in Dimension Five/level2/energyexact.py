"""Exact moment restrictions from the squared norm of the whole centroid.
For a root (x,y), test h(t)||sum_z Phi_l(z)||^2 >= 0.
Cross terms against Phi_l(x)+Phi_l(y) can be checked simultaneously.
"""
from pathlib import Path
from math import comb,factorial
from itertools import combinations, product
from fractions import Fraction as Q
from collections import defaultdict
import numpy as np
import sys
from atoms import BASE
from export import gcdscale,lift
from edge import read,matrices,pivots
from exact import load

def points(path):
    if path.startswith('old') or path=='1418':
        xs,w=read(path)
        return 0,xs,w
    if path.endswith('.json.gz'):
        xs,w=load(path)
        return 0,xs,w
    v=np.load(path)
    if 'N' not in v:
        xs,w=load(path)
        return 0,xs,w
    return int(v['N']),[np.empty((0,0)),np.empty((0,1)),np.empty((0,3)),v['x4']],v['w']
def pscaled(z,D,k):
    if not k:return 1
    a,b=1,z
    for j in range(1,k):
        a,b=b,(2*j+3)*z*b-j*(1 if j==1 else j+2)*D*D*a
    return b
def moments(path,k,d=12):
    N,X,w=points(path)
    q=max(gcdscale(x.flat) for x in X[1:] if len(x))
    z=gcdscale(w)
    D=1<<q;B=1<<z
    U=pscaled(D,D,k)
    if U!=(factorial(k+2)//6*D**k if k else 1):raise ArithmeticError('Gegenbauer normalization')
    M=defaultdict(int);J=defaultdict(int);T=defaultdict(int)
    ws=list(map(lambda x:lift(x,z),w))
    used=len(X[0])
    m=N-2
    for s,A in enumerate(X[1:],2):
        E=list(combinations(range(s),2))
        others=[([l for l,e in enumerate(E) if len(set(e).intersection(f))==1],len(E)-1-i) for i,f in enumerate(E)]
        for row in A:
            t=[lift(x,q) for x in row]
            R=[pscaled(y,D,k) for y in t]
            c=ws[used];used+=1
            for i,(I,j) in enumerate(others):
                a=t[i]
                p=sum(R[l] for l in I)
                if N:
                    # First expression uses the expected total number of
                    # incidences with unmarked sites. J is stored doubled.
                    M[a]+=c*(N*U+2*R[i]+m*p+m*(m-1)*R[j])
                    J[a]+=c*(4*(U+R[i])+m*p)
                    T[a]+=c*2*(U+R[i])
                elif s==2:
                    M[a]+=2*c*(U+R[i]);J[a]+=4*c*(U+R[i]);T[a]+=2*c*(U+R[i])
                elif s==3:
                    M[a]+=c*(U+2*p);J[a]+=2*c*p
                else:
                    M[a]+=2*c*R[j]
    assert used==len(w)
    # For fixed N report the average per distinguished pair. For free size
    # report the integral summed over all pairs without normalization.
    den=6*sum(ws) if N else B
    def accum(W,scale):
        t=[0]*(d+1)
        for u,a in W.items():
            for j in range(d+1):
                t[j]+=a
                a*=u
        return [Q(x,scale*U*den*D**j) for j,x in enumerate(t)]
    return accum(M,1),accum(J,2),accum(T,1)
def test(P):
    p=pivots(P)
    return not p or min(p)>0
def matrix(A,B,C):
    return [x+y for M,N in ((A,B),(B,C)) for x,y in zip(M,N)]
def report(M,J,T):
    a=b=-1
    for d in range(len(M)):
        u,v,w=[matrices(r,d) for r in (M,J,T)]
        if all(map(test,u)):a=d
        if all(test(matrix(A,B,C)) for A,B,C in zip(u,v,w)):b=d
        if d-a>1:break
    print('strongest scalar and augmented degree tested positive definite',a,b)
def score(M,c):
    return sum(a*b*(M[i+j]-2*M[i+j+1]) for i,a in enumerate(c) for j,b in enumerate(c))
def simple(M,r=3,L=10):
    if len(M)<2*r+2:return
    B=np.array([[float(M[i+j]-2*M[i+j+1]) for j in range(r+1)] for i in range(r+1)])
    if np.linalg.eigvalsh(B)[0]>=0:return
    v=np.linalg.eigh(B)[1][:,0]
    best=None
    for a in range(1,L+1):
        for c in product(*[range(int(round(a*x))-2,int(round(a*x))+3) for x in v]):
            if max(map(abs,c))>L:continue
            x=np.array(c)
            if x@B@x>=0:continue
            key=(max(map(abs,c)),sum(map(abs,c)),x@B@x)
            if best is None or key<best[0]:best=(key,c)
    if best is not None:
        c=best[1]
        val=score(M,c)
        assert val<0
        print('simple direction',c,float(val))
        return c
def main():
    file=sys.argv[1]
    for k in map(int,sys.argv[2:]):
        print('source',file,'spherical degree',k,flush=True)
        M,J,T=moments(file,k)
        print('M 1',float(M[0]),'Cauchy with S',float(J[0]),'base norm',float(T[0]))
        report(M,J,T)
        for r in [2,3,4]:
            if simple(M,r,50):break
        print('h0, h1',float(score(M,(0,0,3,4))),float(score(M,(0,2,8,7))),flush=True)
if __name__=='__main__':main()
