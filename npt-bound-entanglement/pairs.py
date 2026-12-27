"""Exact two-site pencils for the four-site endpoint test. Requires python-flint."""
from pathlib import Path
from itertools import product
from functools import reduce
from math import prod
import json
from flint import fmpz_mpoly_ctx

CTX=fmpz_mpoly_ctx.get(('x','y'))
x,y=CTX.gens()
ONE=1+x*0
ZERO=0*x
I=list(product(range(3),repeat=2))
BASIS=list(product(I,I))


def quotient(a,b):
    q,r=divmod(a,b)
    assert not r
    return q


def swap(i,j,k,l):
    # Entry (i,j),(k,l) of P=(2I-F) tensor (2I-F).
    return prod(2*int(a==c and b==d)-int(a==d and b==c)
                for a,b,c,d in zip(i,j,k,l))


def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**j*a*det([r[:j]+r[j+1:] for r in A[1:]])
               for j,a in enumerate(A[0]) if a)


def make(s,with_schur=False):
    # p=sum s_i |ii>. X=M(p tensor I), where M=P^(row transpose).
    X={(i,j):[sum(s[a]*swap((a,a),j,i,l) for a in range(3)) for l in I] for i,j in BASIS}
    D=[[sum(s[a]*X[(a,a),j][h] for a in range(3)) for h in range(9)] for j in I]
    # Invert the three-dimensional diagonal sector and six scalar sectors.
    ind=[0,4,8]
    T=[[D[i][j] for j in ind] for i in ind]
    dt=det(T)
    den=dt
    for i in range(9):
        if i not in ind:
            den=den*quotient(D[i][i],den.gcd(D[i][i]))
    assert den and min(den.coeffs())>0
    adj=[[ZERO]*9 for _ in I]
    for i in range(9):
        if i not in ind:
            adj[i][i]=quotient(den,D[i][i])
    for a,i in enumerate(ind):
        for b,j in enumerate(ind):
            minor=[r[:a]+r[a+1:] for r in T[:b]+T[b+1:]]
            adj[i][j]=(-1)**(a+b)*det(minor)*quotient(den,dt)
    assert all(sum(D[i][k]*adj[k][j] for k in range(9))==den*(i==j)
               for i,j in product(range(9),repeat=2))
    Y={key:[sum(row[k]*adj[k][j] for k in range(9)) for j in range(9)]
       for key,row in X.items()}
    P=[[den*swap(i,j,k,l) for k,l in BASIS] for i,j in BASIS]
    R=[[sum(a*b for a,b in zip(Y[k,j],X[i,l])) for k,l in BASIS] for i,j in BASIS]
    if with_schur:
        # For real p, V^T P V equals V^T M V by partial transposition.
        A={(i,j):[sum(s[a]*swap(i,j,(a,a),l) for a in range(3)) for l in I] for i,j in BASIS}
        assert D==[[sum(s[a]*A[(a,a),j][h] for a in range(3)) for h in range(9)] for j in I]
        B={key:[sum(row[k]*adj[k][j] for k in range(9)) for j in range(9)]
           for key,row in A.items()}
        S=[[P[i][j]-sum(a*b for a,b in zip(B[u],A[v]))
            for j,v in enumerate(BASIS)] for i,u in enumerate(BASIS)]
        return P,R,den,S
    return P,R,den


def components(H):
    unused=set(range(len(H)))
    while unused:
        part=[min(unused)]
        unused.remove(part[0])
        for i in part:
            for j in sorted(unused):
                if H[i][j]:
                    part.append(j)
                    unused.remove(j)
        yield sorted(part)


def psd(H,name,ids=None,verbose=True,positive=lambda p:min(p.coeffs())>0):
    # Polynomial pivoting with positive rescaling. A zero matrix stops.
    assert all(h==H[j][i] for i,row in enumerate(H) for j,h in enumerate(row))
    if ids is None:
        ids=list(range(len(H)))
    else:
        H=[[H[i][j] for j in ids] for i in ids]
    ranks=[]
    for part in components(H):
        M=[[H[i][j] for j in part] for i in part]
        n=len(M)
        pivots=[]
        while M and any(a for row in M for a in row):
            valid=[i for i,row in enumerate(M) if row[i] and positive(row[i])]
            if not valid:
                print('NO PIVOT',name,'block',[ids[h] for h in part],len(pivots),flush=True)
                print('size',len(M),'leading terms', [str(r[i])[:100] for i,r in enumerate(M)])
                raise ArithmeticError(name)
            z=min(valid,key=lambda i: (len(M[i][i]),sum(bool(a) for a in M[i])))
            M[0],M[z]=M[z],M[0]
            for row in M:
                row[0],row[z]=row[z],row[0]
            pivot=M[0][0]
            pivots.append([z,len(pivot),int(pivot.total_degree())])
            M=[[pivot*a-r[0]*b for a,b in zip(r[1:],M[0][1:])] for r in M[1:]]
            g=reduce(lambda a,b:a.gcd(b),(a for r in M for a in r if a),ZERO)
            if g and positive(g):
                M=[[quotient(a,g) for a in r] for r in M]
        ranks.append({'indices':[ids[h] for h in part],'pivots':pivots})
    if verbose:
        print(name, 'size',len(ids),'components',len(ranks),'max size',
              max(len(a['indices']) for a in ranks),'rank',sum(len(a['pivots']) for a in ranks),flush=True)
    return ranks


def linear(P,R,a,b):
    return [[a*u+b*v for u,v in zip(p,r)] for p,r in zip(P,R)]


def test():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    P,R,_=make((ONE,x,y))
    info={}
    info['upper']=psd(linear(P,R,1,-1),'P - R')
    info['lower']=psd(linear(P,R,3,2),'3P + 2R')
    U,V,_=make((ONE,x,ZERO))
    outside=[h for h,(i,j) in enumerate(BASIS) if 2 in i+j]
    inside=sorted(set(range(81))-set(outside))
    assert len(inside)==16 and all(not H[i][j] for H in [U,V] for i in inside for j in outside)
    info['outside']=psd(linear(U,V,2,3),'2P + 3R outside',outside)
    Path(__file__).with_name('pairs.json').write_text(json.dumps(info,indent=1)+'\n',encoding='utf8')
    print('PAIR TESTS PASS')


if __name__=='__main__':
    test()
