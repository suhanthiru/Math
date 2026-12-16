"""Exact two-root tests for flags defined by indicator functions of two angles.

Grid denominator is used only by the table verifier. The inequalities
are valid on the continuous Gram domain for rational interval endpoints.
"""
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from math import lcm
from itertools import combinations
from pathlib import Path
import json,sys,hashlib,time
from gridcheck import records,check,check_pd

def residual(t,u,v,r,s,w,D):
    # The two remaining vertices have two heights each, u,v and r,s.
    # Return the numerator of each projected length squared, projected
    # scalar product, and common denominator.
    if t==-D:
        check(u==-v and r==-s,'antipodal degeneracy')
        return D*D-u*u,D*D-r*r,D*w-u*r,D*D,4
    Z=D*D-t*t
    check(Z>0,'root norm')
    def pair(a,b,c,d):
        return D*(a*c+b*d)-t*(a*d+b*c)
    return (D*D*Z-D*pair(u,v,u,v),D*D*Z-D*pair(r,s,r,s),
            D*w*Z-D*pair(u,v,r,s),D*D*Z,3)
def zonal(k,d,a,b,v):
    if k==0:return 1,1
    if k==1:return v,1
    if k==2:return d*v*v-a*b,d-1
    if k==3:return (d+2)*v**3-3*a*b*v,d-1
    if k==4:return ((d+4)*(d+2)*v**4-6*(d+2)*a*b*v*v+3*(a*b)**2,d*d-1)
    raise ArithmeticError('unsupported harmonic')
def labels(l):
    y=list(map(F,l))
    check(y==sorted(set(y)) and y[0]>-1 and y[-1]<=F(1,2),'partition')
    return y
def verify(table,file,expect=False):
    tm=time.monotonic()
    D,X,B=records(table)
    z=json.loads(Path(file).read_bytes())
    H=labels(z['bands']);G=labels(z['cuts']);m=len(G)+1
    blocks=defaultdict(list)
    for b,k,o,ix in z['blocks']:
        check(0<=b<=len(H) and 0<=k<=4 and o in (0,1),'block name')
        check(ix==sorted(set(ix)) and all(0<=v<m*m and v//m+o<=v%m for v in ix),'index')
        blocks[b].append((k,o,ix))
    print('sha256',*[hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in (table,file)],flush=True)
    hist=defaultdict(list)
    e=list(combinations(range(4),2))
    def pos(x,y):return e.index(tuple(sorted((x,y))))
    for i,(a,b) in enumerate(e):
        j,l=[v for v in range(4) if v!=a and v!=b]
        h,g,r,s,t=pos(a,j),pos(b,j),pos(a,l),pos(b,l),pos(j,l)
        for y,w in zip(X,B,strict=True):
            hist[y[i]].append((y[h],y[g],y[r],y[s],y[t],w))
    check(sum(map(len,hist.values()))==6*len(X),'size')
    bins={x:bisect_right(G,F(x,D)) for x in hist}
    byband=defaultdict(list)
    for t in sorted(hist):
        byband[bisect_right(H,F(t,D))].append(t)
    failed=[];count=0;negdiag=[];complexity=0
    for g in blocks:
        roots=byband[g]
        check(roots,'unrepresented band')
        # Work on the whole ordered-cell basis per band. One pass per
        # root gives the raw coefficients for both parity subspaces.
        rows=blocks[g]
        ks=sorted(set(k for k,o,ix in rows))
        S={k:defaultdict(int) for k in ks}
        T={k:1 for k in ks}
        for t in roots:
            C={k:defaultdict(int) for k in ks}
            for u,v,r,s,w,weight in hist[t]:
                i=m*bins[u]+bins[v];j=m*bins[r]+bins[s]
                a,b,c,Q,dim=residual(t,u,v,r,s,w,D)
                check(a>=0 and b>=0 and a*b>=c*c,'projection')
                for k in ks:
                    h,l=zonal(k,dim,a,b,c)
                    R=C[k]
                    R[i,i]+=weight*l*a**k
                    R[j,j]+=weight*l*b**k
                    R[i,j]+=40*weight*h
                    R[j,i]+=40*weight*h
            for k in ks:
                den=Q**k*zonal(k,dim,1,1,1)[1]
                value=lcm(T[k],den)
                if value!=T[k]:
                    for index in S[k]:S[k][index]*=value//T[k]
                for index,part in C[k].items():S[k][index]+=part*(value//den)
                T[k]=value
        for k,o,ix in rows:
            def terms(i):
                a,b=divmod(i,m)
                return [(i,1)] if a==b else [(i,1),(m*b+a,(-1)**o)]
            def entry(i,j):
                return sum(u*v*S[k][p,q] for p,u in terms(i) for q,v in terms(j))
            M=[[entry(i,j) for j in ix] for i in ix]
            complexity+=len(ix)*(len(ix)+1)//2
            count+=1
            check(all(M[i][j]==M[j][i] for i in range(len(ix)) for j in range(i)),'transpose')
            if not check_pd(M):
                failed.append((g,k,o))
                for l,i in enumerate(ix):
                    if M[l][l]<0:
                        negdiag.append((g,k,o,divmod(i,m),F(41*M[l][l],12*sum(B)*T[k])))
    print('blocks',count,'entries',complexity,'non-PD',len(failed),'negative diagonal',len(negdiag),flush=True)
    if negdiag:
        print('most negative diagonal',min(negdiag,key=lambda y:y[-1]))
    if expect:
        check(len(negdiag)>0,'expected strictly negative diagonal')
        print('PASS infeasible by a strict diagonal sign')
    else:
        check(not failed,'blocks not positive definite')
        print('PASS indicator and angular weights')
    print('time',round(time.monotonic()-tm,2),flush=True)
if __name__=='__main__':
    verify(sys.argv[1],sys.argv[2],sys.argv[3:]==['reject'])
