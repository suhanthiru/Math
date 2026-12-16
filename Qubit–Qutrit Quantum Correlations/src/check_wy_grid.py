"""Standard-library certificate replay, via fraction-free Schur complements
and an integer interpolation grid. Independent from the coefficient checker.
"""
from check_grid import check, vec,rot,parts,field,cost,mon,quadratic,dot
from itertools import combinations_with_replacement
from pathlib import Path
import json,sys

def psd(A):
    check(A==[list(r) for r in zip(*A)],'Gram symmetry')
    r=0
    d=1
    while A:
        a=A[0][0]
        v=A[0][1:]
        check(a>=0,'negative pivot')
        if a==0:
            check(not any(v),'invalid zero pivot')
            A=[w[1:] for w in A[1:]]
            continue
        # Principal pivots are determinants of selected principal blocks.
        # B is the Schur complement multiplied by a/d > 0.
        n=len(v)
        B=[[0]*n for _ in range(n)]
        for j in range(n):
            for k in range(j+1):
                t,m=divmod(a*A[j+1][k+1]-v[j]*v[k],d)
                check(m==0,'inexact division')
                B[j][k]=B[k][j]=t
        d,A=a,B
        r+=1
    print('exact nonnegative elimination, rank',r,flush=True)

def check_all(path):
    data=json.loads(Path(path).read_text())
    d=data['denominator']
    G,B,H,K=[data[k] for k in ['V','W','L','Z']]
    check(type(d) is int and d>0,'denominator')
    for m in G,B,H,K:
        check(len(m)==60 and all(len(r)==60 and all(type(a)==int for a in r) for r in m),'matrix entries')
    e=[[1,0,0],[0,1,0],[1,1,0]]
    count=0
    for grid in combinations_with_replacement(range(9),4):
        t=[grid.count(i) for i in range(9)]
        S=vec(t);T=rot(S);b=parts(T)
        check(vec(b)==T,'Fourier convention')
        for l in e:
            x=mon(t,l);y=mon(b,l)
            for F,u,v in ((G,0,1),(H,1,0)):
                check(quadratic(F,x,x)==d*cost(S,l,u,v),'Q diagonal')
                check(quadratic(F,y,y)==d*cost(T,l,u,v),'R diagonal')
                count+=2
        for l in e[:2]:
            x=mon(t,l);U=field(S,l)
            for k in e[:2]:
                y=mon(b,k);V=rot(field(T,k),-1)
                target=dot(S,S)*dot(U,V)-dot(S,U)*dot(S,V)
                check(2*(quadratic(B,x,y)+quadratic(K,x,y))==-d*target,'cross term')
                count+=1
    check(count==7920,'grid size')
    print('VERIFIED',count,'integer grid identities',flush=True)
    for L,Z,a,c,f in ((G,B,6,3,2),(H,K,1,1,1)):
        rows=[[a*x for x in u]+[c*y for y in v] for u,v in zip(L,Z)]
        rows+=[[c*x for x in u]+[f*y for y in v] for u,v in zip(zip(*Z),L)]
        psd(rows)
        if a==6:
            # Regenerate the locations using the off-diagonal monomials.
            coeff=[0]*60
            for j in range(3):
                t=[0]*9
                t[j+3]=t[j+6]=1
                D=[0,1,2]
                x=mon(t,D)
                active=[i for i,u in enumerate(x) if u]
                check(len(active)==3,'real and imaginary product coordinates')
                for i,m in zip(active,[1,6,9]):
                    check(coeff[i]==0,'overlapping coordinates')
                    coeff[i]=m
            for i,s in enumerate([a*v for v in coeff]+[f*v for v in coeff]):
                rows[i][i]-=(7*d//16)*s
            check(d%16==0,'integer correction')
            print('off-diagonal remainder',flush=True)
            psd(rows)
if __name__=='__main__':
    check_all(sys.argv[1] if len(sys.argv)>1 else 'inputs/wy.json')
