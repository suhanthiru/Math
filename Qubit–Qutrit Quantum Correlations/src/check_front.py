"""Polynomial verification of a continuous family of qutrit covariances.
Uses exact multivariate expansion and characteristic polynomials over Z.
The generator, numerical solution and affine system are not inputs.
"""
import json, math, sys, hashlib
from pathlib import Path
from fractions import Fraction as Fr
from check_covariance import *

def parse(file,trial=False):
    raw=Path(file).read_bytes()
    a=json.loads(raw)
    print(file,hashlib.sha256(raw).hexdigest(),flush=True)
    d=a['den']
    need(type(d)is int and d>0,'scale')
    t=Fr(a['t'])
    w=a['weak']
    if not trial:need(t==1 and w is None,'expected strong certificate')
    c=tuple(map(Fr,w))if w is not None else None
    F=[]
    for m in a['coeff']:
        need(len(m)==60 and all(len(r)==120 and all(type(x)is int for x in r)for r in m),'matrix entries')
        G=[r[:60]for r in m];B=[r[60:]for r in m]
        need(G==list(map(list,zip(*G))),'symmetry')
        F.append(m+[list(x)+y for x,y in zip(zip(*B),G)])
    need(len(F)==3,'degree')
    return d,t,c,F,a['congruence']

def polycheck(d,t0,c,J):
    R=fmpz_mpoly_ctx.get([f's{k}'for k in range(9)]+['d0','d1','f0','f1','u'])
    u=R.gens()[-1]
    v=list(R.gens())
    s=v[:9];D=diag(v[9:11]+[0]);f=v[11:13]+[0]
    S=encode(s)
    U=mat(lambda i,j:[(2,0),(-1,1),(-1,-1)][(i*j)%3])
    need(mm(adj(U),U)==diag([12]*3),'Fourier')
    F=mm(U,diag(f),adj(U))
    Z=mm(adj(U),S,U)
    P=mm(S,S)
    N=tr(P)
    def costs(M):
        a=tr(mm(P,M,M))
        return N*a-tr(mm(P,M))**2,N*(a-tr(mm(S,M,S,M)))
    V,L=[144*x+y for x,y in zip(costs(D),costs(F))]
    C=12*(N*(tr(mm(P,D,F))+tr(mm(S,D,S,F)))-2*tr(mm(P,D))*tr(mm(P,F)))
    phi=[144*x for x in features(s,v[9:11]+[0])]+features(decode(Z),f)
    def ev(G):
        return sum(x*sum(a*y for a,y in zip(row,phi)if a)for row,x in zip(G,phi))
    lhs=sum(u**i*ev(G) for i,G in enumerate(J))
    h=t0.denominator;t=h*u+t0.numerator
    if c is None:
        scale=2*h*h
        ell=4*t*t-h*t-2*h*h
    else:
        b0,b1=c
        g=math.lcm(b0.denominator,b1.denominator)
        scale=g*h*h
        ell=3*t*(int(g*b0)*t+int(g*b1)*h)
    target=(scale//h)*((h+t)*V-3*t*C)+ell*L
    need(scale*lhs==144*d*target,'qutrit polynomial identity')
    print('polynomial coefficients',len(target),'OK',flush=True)

def interp(vals):
    # Return n! times the polynomial in monomial coordinates, n+1 inputs.
    n=len(vals)-1
    y=[list(x)for x in vals]
    fac=math.factorial(n)
    A=[[0]*(n+1)for _ in y[0]]
    pol=[1]
    for k in range(n+1):
        for row,a in zip(A,y[0]):
            for j,b in enumerate(pol):
                row[j]+=fac*a*b
        y=[[b-a for a,b in zip(q,r)]for q,r in zip(y,y[1:])]
        pol=[a-k*b for a,b in zip([0]+pol,pol+[0])]
        fac//=k+1
    return A

def positive(poly,n=0):
    while len(poly)>1 and not poly[-1]:poly.pop()
    if min(poly)>=0:return True
    if n>=18 or poly[0]<0 or poly[-1]<0:return False
    # Two projective half-lines. Return false when the finite test is inconclusive.
    shift=lambda p:[sum(math.comb(k,i)*a for k,a in enumerate(p)if k>=i)for i in range(len(p))]
    return positive(shift(poly),n+1) and positive(shift(poly[::-1]),n+1)

def charcheck(J,B):
    W=fmpz_mat([row for sub in B for row in sub])
    need(W.nrows()==W.ncols()==120 and W.det()!=0,'congruence')
    H=[W*fmpz_mat(G)*W.transpose()for G in J]
    n=0;count=0;rank=0;raw=0
    for z in B:
        h=len(z)
        A=[]
        for G in H:
            need(all(not G[i,j]for i in range(n,n+h)for j in range(n)),'block decomposition')
            A.append(fmpz_mat([[G[i,j]for j in range(n,n+h)]for i in range(n,n+h)]))
        n+=h
        values=[]
        for j in range(2*h+1):
            P=A[0]+j*A[1]+(j*j)*A[2]
            values.append([int(x)for x in (-P).charpoly().coeffs()])
        pols=interp(values)
        rank+=h-next(i for i,row in enumerate(pols)if row[0])
        for i,row in enumerate(pols):
            count+=1
            raw+=int(min(row)<0)
            need(positive(row),f'block ending {n} degree {i}')
    print('checked blocks',list(map(len,B)),'rank at zero',rank,
          'polynomials',count,'requiring shifts',raw,flush=True)

def run(file,trial=False):
    d,t,c,J,B=parse(file,trial)
    print('t from',t,'weaker parameters',c,flush=True)
    polycheck(d,t,c,J)
    charcheck(J,B)
    print('COVARIANCE CURVE VERIFIED')
if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else 'inputs/front.json','--trial' in sys.argv)
