"""Second check, using rational recurrences and conservative reversed Schur tests."""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
from itertools import product
import json

def test(a,msg):
    if not a: raise ArithmeticError(msg)

def positive(M):
    # Rounding, followed by subtracting the order, gives a Loewner lower bound.
    S=len(M)
    B=[[F((v*10**18)//1-S*(i==j)) for j,v in enumerate(row)] for i,row in enumerate(M)]
    test(B==list(map(list,zip(*B))),"symmetry")
    while B:
        row=B.pop()
        d=row.pop()
        test(d>0,"Schur pivot")
        for i,b in enumerate(B):
            c=b.pop()/d
            for j,v in enumerate(row): b[j]-=c*v

def run(name,goal):
    data=json.loads(Path(__file__).with_name(name).read_text(),parse_float=str)
    T=list(map(F,data['grid']))
    test(F(data['N'])==goal and max(T)==F(1,2) and min(T)>-1,"parameters")
    I=range(len(T))
    test(len(set(T))==len(I),"distinct nodes")
    h={(i,j,k):F(w) for i,j,k,w in data['triples']}
    test(len(h)==len(data["triples"]) and all(all(type(x)==int for x in row) for row in data["triples"]),"unique integer rows")
    test(all(0<=i<=j<=k<len(T) and w>0 for (i,j,k),w in h.items()),"weights")
    table={(i,j,k):h[tuple(sorted((i,j,k)))] for i,j,k in product(I,repeat=3)
            if tuple(sorted((i,j,k))) in h}
    Z=sum(table.values())/((goal-1)*(goal-2))
    B=[[sum(table.get((i,j,k),0) for k in I)/Z for j in I] for i in I]
    A=[sum(row)/(goal-2) for row in B]
    test(sum(A)==goal-1 and min(A)>0,"mass")
    C=[[B[i][j]+A[i]*(i==j)-A[i]*A[j] for j in I] for i in I]
    test(all(sum(row)==0 for row in C),"centering")
    positive([row[1:] for row in C[1:]])
    if goal==44:
        rows=data["hist"]
        test(all(all(type(x)==int and x>=0 for x in r) and len(r)==len(T)+1
                 and sum(r[:-1])==43 and r[-2]<=14 for r in rows),"integral laws")
        W=sum(r[-1] for r in rows)
        test(W>0 and T[-1]==F(1,2),"histogram mass and contact index")
        for i,j in product(I,repeat=2):
            test(sum(r[i]*r[j]*r[-1] for r in rows)==W*(B[i][j]+A[i]*(i==j)),"raw second moments")
    # Laplace integral on S^4.  Even moments on S^3 are Catalan(j)/4^j.
    m=64
    e=[F(comb(2*j,j), (j+1)*4**j) for j in range(m+1)]
    t=max(map(abs,T))
    tail=sum(comb(m,j)*t**(2*m-2*j)*(1-t*t)**j*e[j] for j in range(m+1))
    test((goal-1)*tail<1,"angular tail")
    for k in range(1,2*m):
        v=F(1)
        for x,a in zip(T,A):
            v+=a*sum(comb(k,2*j)*x**(k-2*j)*(x*x-1)**j*e[j] for j in range(k//2+1))
        test(v>0,"angular sum")
    # Direct projected polynomial values times sqrt(R_i R_j) at odd degrees.
    R=[1-x*x for x in T]
    bounds=[F(0)]*len(T)
    params=[]
    for (i,j,k),wt in table.items():
        c=T[k]-T[i]*T[j]
        rho=R[i]*R[j]
        test(rho>c*c,"strict Gram domain")
        t=rho/(rho-c*c)
        bounds[i]+=(isqrt(t.numerator//t.denominator)+1)*wt/Z
        if i>=j: params.append((i,j,c,rho,wt/Z))
    test(all(b<100*a for a,b in zip(A,bounds)),"tail for k>=99")
    p=[F(0)]*len(params)
    q=[F(1)]*len(params)
    for k in range(1,99):
        M=[[F(0)]*len(T) for _ in T]
        for i in I: M[i][i]=(k+1)*A[i]*(R[i] if k%2 else 1)
        for s,(i,j,c,rho,b) in enumerate(params):
            p[s],q[s]=q[s],2*c*q[s]/(1 if k%2 else rho)-p[s]
            M[i][j]+=q[s]*b
            M[j][i]=M[i][j]
        positive(M)
    print("Independent PASS",name,"Laplace tail from 128, projection tail from 99",flush=True)

if __name__=='__main__':
    run("counts44.json",F(44))
    run("trial44.7_15.json",F(447,10))

