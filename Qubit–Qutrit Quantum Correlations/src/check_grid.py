"""Independent standard-library verification of the covariance identity.

Integer coordinates in Z[sqrt(-3)] with no flint, array packages, or imports
from the search or the other verifier. A finite grid determines the form.
A float calculation only proposes an integer change of coordinates. Every
acceptance uses exact integer/rational comparisons.
"""
from fractions import Fraction
from itertools import combinations_with_replacement,combinations
import math,sys,json
from pathlib import Path

def check(x,msg):
    if not x: raise ValueError(msg)
def matmul(A,B):
    bt=list(zip(*B))
    return [[sum(x*y for x,y in zip(a,b)) for b in bt] for a in A]

def sharp_direction(q,r):
    # Coordinates of 4 P_w and 6(P_q+P_r) in the first basis.
    # P_w projects onto the common perpendicular, as in the sharpness proof.
    w=[2*int(i!=q) for i in range(3)]
    h=[2+6*int(i==q) for i in range(3)]
    for k in (0,1):
        z=[(2,0),(-1,1),(-1,-1)][(-r)%3][k]
        w.extend(-z*int(i==q) for i in range(3))
        h.extend([z]*3)
    d=[int(i==q) for i in range(3)]
    return [x-y-z for x,y,z in zip(mon([a+b for a,b in zip(w,h)],d),mon(w,d),mon(h,d))]

def nullspace(A):
    # The linear-in-t part of Phi(S_t, d, f) for each of the nine pairs.
    W=[sharp_direction(q,r)+sharp_direction(r,-q) for q in range(3) for r in range(3)]
    check(all(not any(row) for row in matmul(W,A)),'kernel identities')
    # Independence modulo 101 implies independence over the reals.
    m=0
    for j in range(len(A)):
        i=next((i for i in range(m,9) if W[i][j]%101),None)
        if i is None: continue
        W[i],W[m]=W[m],W[i]
        for k in range(m+1,9):
            W[k]=[(x*W[m][j]-y*W[k][j])%101 for x,y in zip(W[k],W[m])]
        m+=1
    check(m==9,'independent kernel vectors')
    return m

def positive(A,d):
    n=len(A)
    # Start with a numerical Cholesky proposal for a full-rank principal block.
    L=[];piv=[];R=[]
    for i in range(n):
        v=[]
        for j,k in enumerate(piv):
            v.append((A[i][k]/d-sum(x*y for x,y in zip(v,L[j])))/L[j][j])
        g=A[i][i]/d-sum(x*x for x in v)
        if g<1.e-8:continue
        h=len(L)
        w=[-sum(v[l]*R[l][j] for l in range(j,h))/math.sqrt(g) for j in range(h)]
        R.append(w+[1/math.sqrt(g)])
        L.append(v+[math.sqrt(g)]);piv.append(i)
    M=[[A[i][j] for j in piv] for i in piv]
    Y=[[round(t*10**7) for t in r]+[0]*(len(L)-len(r)) for r in R]
    C=matmul(matmul(Y,M),list(zip(*Y)))
    check(len(L)>0 and all(2*r[i]>sum(abs(z) for z in r) for i,r in enumerate(C)),
          'integer congruence not strictly diagonally dominant')
    # A positive subspace and a kernel with complementary dimensions
    # exhaust the ambient space, so there is no negative direction.
    check(len(L)+nullspace(A)==n,'positive rank and nullity')
    print('exact congruence and rank check:',len(L),flush=True)

def vec(h):
    return [[(h[i] if i==j else h[3+3-i-j],
              0 if i==j else (1 if (j-i)%3==1 else -1)*h[6+3-i-j]) for j in range(3)] for i in range(3)]
def parts(A):
    return [A[i][i][0] for i in range(3)]+[A[i][j][k] for k in (0,1) for i,j in [(1,2),(2,0),(0,1)]]
def dot(A,B):
    return sum(x*u+3*y*v for a,b in zip(A,B) for (x,y),(u,v) in zip(a,b))
def rot_entry(H,r,c,sign):
    # DFT^* H DFT times 6, inverse when sign=-1
    a=b=0
    for i in range(3):
        for j in range(3):
            x,y=H[i][j]
            u,v=[(2,0),(-1,1),(-1,-1)][(sign*(j*c-i*r))%3]
            a+=x*u-3*y*v
            b+=x*v+y*u
    return a,b
def rot(H,sign=1):
    return [[rot_entry(H,i,j,sign) for j in range(3)] for i in range(3)]

def field(A,d):
    # 2*Jordan product of A and diagonal d
    return [[((d[i]+d[j])*x,(d[i]+d[j])*y)
             for j,(x,y) in enumerate(row)] for i,row in enumerate(A)]
def cost(A,d,u,v):
    e=[sum(x*x+3*y*y for x,y in row) for row in A]
    var=sum(e[i]*e[j]*(d[i]-d[j])**2 for i,j in combinations(range(3),2))
    skew=sum(e)*sum((A[i][j][0]**2+3*A[i][j][1]**2)*(d[i]-d[j])**2
                    for i,j in combinations(range(3),2))
    return v*var+u*skew

def mon(t,d):
    index=[[0],[1],[2],[1,2],[0,2],[0,1],[1,2],[0,2],[0,1]]
    out=[]
    for i,j in combinations_with_replacement(range(9),2):
        cols=sorted(set(index[i]+index[j]))
        out.extend(t[i]*t[j]*(d[l]-d[cols[0]]) for l in cols[1:])
    return out
def quadratic(G,x,y):
    return sum(xi*sum(a*yj for a,yj in zip(r,y) if yj)
               for r,xi in zip(G,x) if xi)
def main(path):
    data=json.loads(Path(path).read_text())
    d=data['denominator'];G=data['diagonal'];B=data['cross']
    check(type(d) is int and d>0,'denominator')
    for m in G,B:
        check(len(m)==60 and all(len(r)==60 and all(type(a)==int for a in r) for r in m),'matrix entries')
    check(G==list(map(list,zip(*G))),'symmetry')
    A=[G[i]+B[i] for i in range(60)]+[[B[j][i] for j in range(60)]+G[i] for i in range(60)]
    lam=Fraction(data['coefficient']);u=lam.numerator;v=lam.denominator
    check(lam==2,'coefficient must be exactly two')
    positive(A,d)
    e=[[1,0,0],[0,1,0],[1,1,0]]
    count=0
    for grid in combinations_with_replacement(range(9),4):
        t=[grid.count(i) for i in range(9)]
        S=vec(t);T=rot(S);b=parts(T)
        check(vec(b)==T,'wrong convention')
        for l in e:
            x=mon(t,l);y=mon(b,l)
            check(v*quadratic(G,x,x)==d*cost(S,l,u,v),'Q block')
            check(v*quadratic(G,y,y)==d*cost(T,l,u,v),'R block')
            count+=2
        for l in e[:2]:
            x=mon(t,l);U=field(S,l)
            for k in e[:2]:
                y=mon(b,k);V=rot(field(T,k),-1)
                # 36 times 2 times the centered (ordinary + square-root) covariance
                target=dot(S,S)*dot(U,V)-dot(S,U)*dot(S,V)
                check(2*quadratic(B,x,y)==-d*target,'cross block')
                count+=1
    check(count==4950,'grid size')
    print('VERIFIED',count,'integer grid identities at coefficient',lam)
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'inputs/covariance_sharp.json')
