"""Exact coefficient proof in Z[j]/(j^2+3) using python-flint. No optimizer.
Run from the project root. Nothing depends on Python assert statements.
"""
from flint import fmpz_mat, fmpz_mpoly_ctx
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import sys,json,hashlib

def need(check,msg):
    if not check: raise ArithmeticError(msg)

# Pairs (real polynomial, coefficient of sqrt(-3)).
def plus(z,w):return (z[0]+w[0],z[1]+w[1])
def mul(z,w):
    a,b=z;c,d=w
    return (a*c-3*b*d,a*d+b*c)
def conj(z):return (z[0],-z[1])
def triple(a,b,c):return plus(plus(a,b),c)
def mat(fn):return [[fn(i,j) for j in range(3)] for i in range(3)]
def mm(A,B,*other):
    V=mat(lambda i,j:triple(*(mul(A[i][k],B[k][j]) for k in range(3))))
    return mm(V,*other) if other else V
def adj(A):return mat(lambda i,j:conj(A[j][i]))
def diag(a):return mat(lambda i,j:(a[i] if i==j else 0,0))
def tr(A):return sum(A[i][i][0] for i in range(3))
def decode(H):
    return [H[i][i][0] for i in range(3)]+[H[(i+1)%3][(i+2)%3][k] for k in (0,1) for i in range(3)]
def encode(s):
    H=diag(s[:3])
    for i in range(3):
        a,b=(i+1)%3,(i+2)%3
        H[a][b]=(s[i+3],s[i+6])
        H[b][a]=conj(H[a][b])
    return H
def features(s,d):
    edge=[{i} for i in range(3)]+[set(range(3))-{i} for i in range(3)]*2
    result=[]
    for i,j in combinations_with_replacement(range(9),2):
        k,*other=sorted(edge[i]|edge[j])
        for t in other: result.append(s[i]*s[j]*(d[t]-d[k]))
    need(len(result)==60,'feature dimension')
    return result

def verify(path):
    data=Path(path).read_bytes()
    print(path,hashlib.sha256(data).hexdigest(),flush=True)
    cert=json.loads(data)
    lam=Fraction(cert['coefficient'])
    u,v=lam.numerator,lam.denominator
    need(lam==2,'coefficient must be exactly two')
    d0=cert['denominator']
    G,B=cert['diagonal'],cert['cross']
    need(type(d0) is int and d0>0,'denominator')
    for M in G,B:
        need(len(M)==60 and all(len(r)==60 and all(type(a) is int for a in r) for r in M),'integer dimensions')
    A=[g+b for g,b in zip(G,B)]+[list(b)+g for g,b in zip(G,zip(*B))]
    J=fmpz_mat(A)
    need(J==J.transpose(),'nonsymmetric matrix')
    # det(t I + J) has positive leading coefficient. For real symmetric J,
    # nonnegative coefficients exclude negative eigenvalues.
    cp=(-J).charpoly()
    need(all(z>=0 for z in cp.coeffs()),'characteristic polynomial')
    print('exact Gram rank',J.rank(),'of 120, characteristic coefficients nonnegative',flush=True)
    R=fmpz_mpoly_ctx.get([f's{k}' for k in range(9)]+['d0','d1','f0','f1'])
    V=list(R.gens())
    s=V[:9];d=V[9:11]+[0];f=V[11:]+[0]
    S=encode(s);D=diag(d)
    # U=2 sqrt(3) times the unitary Fourier matrix, U^* U=12 I.
    U=mat(lambda i,j:[(2,0),(-1,1),(-1,-1)][(i*j)%3])
    need(mm(adj(U),U)==diag([12]*3),'Fourier normalization')
    F=mm(U,diag(f),adj(U)) # 12 times physical observable
    T=mm(adj(U),S,U)       # 12 times Fourier coordinates of S
    P=mm(S,S)
    N=tr(P)
    def one(M):
        t=tr(mm(P,M,M))
        return v*(N*t-tr(mm(P,M))**2)+u*N*(t-tr(mm(S,M,S,M)))
    cross=N*(tr(mm(P,D,F))+tr(mm(S,D,S,F)))-2*tr(mm(P,D))*tr(mm(P,F))
    target=144*one(D)+one(F)-24*v*cross # 144 v times the homogeneous polynomial
    phi=[144*x for x in features(s,d)]+features(decode(T),f)
    value=sum(x*sum(a*y for a,y in zip(row,phi) if a) for row,x in zip(A,phi))
    need(v*value==144*d0*target,'polynomial mismatch')
    print('coefficient',lam,'|',len(target),'nonzero target monomials | exact identity VERIFIED')
    return lam

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'inputs/covariance_sharp.json')
