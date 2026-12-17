"""Independent standard-library checker for the qutrit covariance curve.
Integer grid identities at three values of the parameter. Positivity via
polynomial pivots, with exact division and signs on the positive ray.
"""
import json,sys
from pathlib import Path
from math import comb
from check_grid import (vec,rot,parts,field,dot,cost,mon,quadratic,check,
                        combinations_with_replacement)
def trim(P):
    while P and not P[-1]:P.pop()
    return P
def add(P,Q):
    h=[0]*max(len(P),len(Q))
    for i,x in enumerate(P):h[i]+=x
    for i,x in enumerate(Q):h[i]+=x
    return trim(h)
def mul(P,Q):
    a=[0]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Q):a[i+j]+=x*y
    return trim(a)
def subprod(P,Q,U,V):
    return add(mul(P,Q),[-z for z in mul(U,V)])
def div(P,Q):
    A=P[:]
    check(len(Q)>0,'zero polynomial pivot')
    q=[0]*(len(P)-len(Q)+1)
    for k in reversed(range(len(q))):
        d,r=divmod(A[k+len(Q)-1],Q[-1])
        check(r==0,'non-integral quotient')
        q[k]=d
        for i,v in enumerate(Q):A[k+i]-=v*d
    check(not any(A),'polynomial remainder')
    return trim(q)

def shift(P,n):
    return [sum(c*comb(i,j)*n**(i-j) for i,c in enumerate(P)if i>=j) for j in range(len(P))]

def bernstein(P,depth=0):
    if all(x>=0 for x in P):return True
    if P[0]<0 or P[-1]<0 or depth>14:return False
    # For u>=1, use u=1+v. For 0<u<=1 use u=1/(1+v).
    return bernstein(shift(P,1),depth+1) and bernstein(shift(P[::-1],1),depth+1)

def pivot(A):
    # For all but finitely many positive u this is symmetric elimination
    # with strictly positive pivots (ratios of successive principal minors).
    # The final block must vanish as a polynomial. Continuity suffices.
    d=[1];r=0;changes=0
    while A:
        i=next((i for i in range(len(A))if A[i][i] and bernstein(A[i][i])),None)
        if i is None:
            check(all(not v for row in A for v in row),'indefinite or no sign proof')
            break
        r+=1
        if i:changes+=1
        e=A[i][i]
        keep=list(range(len(A)))
        keep.pop(i)
        A=[[div(subprod(e,A[u][v],A[u][i],A[i][v]),d) for v in keep]for u in keep]
        d=e
    return r,changes

def independent(W):
    n=len(W)
    for p in [1009,1013,1019,1021]:
        U=[[a%p for a in row]for row in W]
        for i in range(n):
            r=next((j for j in range(i,n)if U[j][i]),None)
            if r is None:break
            a=U[r][i]
            U[i],U[r]=U[r],U[i]
            for j in range(i+1,n):
                if U[j][i]:
                    b=U[j][i]
                    U[j]=[(a*u-b*v)%p for u,v in zip(U[j],U[i])]
        else:return p
    raise ArithmeticError('change of basis needs another prime')

def signs(gs,blocks):
    W=[row for b in blocks for row in b]
    check(len(W)==120 and all(len(u)==120 for u in W),'shape')
    check(all(type(x)is int for row in W for x in row),'integer congruence')
    print('basis invertible modulo',independent(W),flush=True)
    # Form the lower triangle without a matrix library.
    sp=[[(i,x)for i,x in enumerate(row)if x]for row in W]
    T=[[[sum(x*g[i][j]for i,x in row) for j in range(120)]for row in sp]for g in gs]
    def a(i,j):
        return trim([sum(x*m[i][k]for k,x in sp[j]) for m in T])
    start=0;r=0;changes=0
    for b in blocks:
        I=range(start,start+len(b))
        check(not any(a(i,j) for i in I for j in range(start)),'off-diagonal coefficients')
        A=[[a(i,j)for j in I]for i in I]
        rank,j=pivot(A)
        r+=rank
        changes+=j
        start+=len(b)
    print('polynomial rank',r,'pivot changes',changes,flush=True)

def identities(Gs,Bs,d):
    e=[[1,0,0],[0,1,0],[1,1,0]]
    number=0
    for grid in combinations_with_replacement(range(9),4):
        s=[grid.count(i)for i in range(9)]
        S=vec(s);T=rot(S);b=parts(T)
        check(vec(b)==T,'transform')
        for v in e:
            for a,l in [(s,S),(b,T)]:
                x=mon(a,v)
                c1=cost(l,v,0,1);c2=cost(l,v,1,0)
                vals=[quadratic(g,x,x) for g in Gs]
                for t in [1,2,5]:
                    j=t-1
                    target=2*(t+1)*c1+(4*t*t-t-2)*c2
                    check(2*sum(h*j**k for k,h in enumerate(vals))==d*target,'diagonal')
                    number+=1
        for r in e[:2]:
            x=mon(s,r);U=field(S,r)
            for v in e[:2]:
                y=mon(b,v);Y=rot(field(T,v),-1)
                z=dot(S,S)*dot(U,Y)-dot(S,U)*dot(S,Y)
                vals=[quadratic(g,x,y)for g in Bs]
                for t in [1,2,5]:
                    j=t-1
                    check(4*sum(h*j**k for k,h in enumerate(vals))==-3*d*t*z,'cross')
                    number+=1
    check(number==14850,'grid size')
    print('integer evaluations passed',number,flush=True)

def run(path):
    f=json.loads(Path(path).read_text())
    check(f['t']=='1' and f['weak'] is None,'intended bound')
    d=f['den']
    check(type(d)is int and d>0,'denominator')
    H=f['coeff'];check(len(H)==3,'degree')
    Gs=[];Bs=[];J=[]
    for h in H:
        check(len(h)==60 and all(len(r)==120 and all(type(x)is int for x in r) for r in h),'entries')
        A=[r[:60] for r in h];B=[r[60:]for r in h]
        check(A==[list(r)for r in zip(*A)],'symmetric')
        J.append(h+[[B[j][i]for j in range(60)]+A[i]for i in range(60)])
        Gs.append(A);Bs.append(B)
    signs(J,f['congruence'])
    identities(Gs,Bs,d)
    print('CONTINUOUS COVARIANCE BOUND PASSED')
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'inputs/front.json')
