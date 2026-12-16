"""Generate an exact obstruction to extending the marked-position weights to 14.

SciPy finds a sparse support. Fractional elimination gives integer multiplicities.
"""
from fractions import Fraction
import math
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from find_weights import words
from check_weights import features

def types(n):
    S=set()
    for w in words(n):
        def norm(x):
            y={};return tuple(y.setdefault(z,len(y)) for z in x)
        S.add(min(norm(s[i:]+s[:i]) for i in range(n) for s in (w,w[::-1])))
    return sorted(S)

def build(n):
    X=types(n)
    rows={}
    for j,w in enumerate(X):
        for s in (w,w[::-1]):
            for i in range(n):
                a=s[i:]+s[:i]
                (_,m),v=next(features(a))
                rows.setdefault(m,[0]*len(X))[j]+=v
    return X,list(rows.values())

def kernel_ray(A):
    n=len(A[0]);r=0;lead=[]
    M=[list(map(Fraction,l)) for l in A if any(l)]
    for j in range(n):
        s=next((i for i in range(r,len(M)) if M[i][j]),None)
        if s is None:continue
        lead.append(j)
        M[s],M[r]=M[r],M[s]; h=M[r][j]
        M[r]=[x/h for x in M[r]]
        for i in range(len(M)):
            if i==r or not M[i][j]:continue
            c=M[i][j]
            M[i]=[x-c*y for x,y in zip(M[i],M[r])]
        r+=1
    if r!=n-1:raise ValueError(('rank',r,n))
    j,=set(range(n))-set(lead)
    z=[Fraction(1)]*n
    for a,b in enumerate(lead):z[b]=-M[a][j]
    lcm=math.lcm(*(q.denominator for q in z))
    ans=[int(q*lcm) for q in z]
    if min(ans)<1:raise ValueError('not positive')
    return ans

def main():
    X,A=build(14);m=len(X)
    sol=linprog(np.zeros(m),A_eq=A+[[1]*m],b_eq=[0]*len(A)+[1],method='highs')
    if not sol.success:raise ValueError(sol.message)
    I=[i for i in range(m) if sol.x[i]>1e-9]
    z=kernel_ray([[row[i] for i in I] for row in A])
    print('words',m,'support',len(I),'max',max(z),'sum',sum(z))
    Path('certificates/obstruction14.txt').write_bytes(''.join(
        ''.join(map(str,X[i]))+' '+str(t)+'\n' for i,t in zip(I,z)).encode('ascii'))
if __name__=='__main__':main()
