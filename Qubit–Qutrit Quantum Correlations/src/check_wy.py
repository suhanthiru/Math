"""Sharp weighted Fisher inequality: exact polynomial and spectral tests.
Use the same integer Fourier convention as check_covariance.py.
"""
from check_covariance import *
def verify_wy(path):
    data=Path(path).read_bytes()
    print(path,hashlib.sha256(data).hexdigest(),flush=True)
    cert=json.loads(data)
    h=cert['denominator']
    need(type(h) is int and h>0,'positive denominator')
    V,W,L,Z=[cert[k] for k in 'VWLZ']
    for M in V,W,L,Z:
        need(len(M)==60 and all(len(r)==60 and all(type(a) is int for a in r) for r in M),'integer dimensions')
    def block(A,B,x,y,z):
        return fmpz_mat([[x*t for t in a]+[y*t for t in b] for a,b in zip(A,B)]
                     +[[y*t for t in b]+[z*t for t in a] for a,b in zip(A,zip(*B))])
    for J in (block(V,W,6,3,2),block(L,Z,1,1,1)):
        need(J==J.transpose(),'Gram symmetry')
        cp=(-J).charpoly()
        need(all(z>=0 for z in cp.coeffs()),'nonnegative characteristic coefficients')
        print('exact Gram rank',J.rank(),'of 120, no negative eigenvalue',flush=True)
    # Quantitative off-diagonal remainder for the first matrix.
    J=16*block(V,W,6,3,2)
    for i,op in enumerate((6,2)):
        for group,factor in [([27,37,45],1),([32,42,50],6),([51,56,59],9)]:
            for j in group:
                u=60*i+j
                J[u,u]-=op*factor*7*h
    need(all(z>=0 for z in (-J).charpoly().coeffs()),'remainder characteristic coefficients')
    print('strengthened Gram rank',J.rank(),'of 120, no negative eigenvalue',flush=True)
    R=fmpz_mpoly_ctx.get([f's{k}' for k in range(9)]+['d0','d1','f0','f1'])
    var=list(R.gens())
    s=var[:9];d=var[9:11]+[0];f=var[11:]+[0]
    S=encode(s);D=diag(d)
    U=mat(lambda i,j:[(2,0),(-1,1),(-1,-1)][(i*j)%3])
    need(mm(adj(U),U)==diag([12]*3),'Fourier normalization')
    F=mm(U,diag(f),adj(U))
    T=mm(adj(U),S,U)
    P=mm(S,S)
    N=tr(P)
    cross=N*(tr(mm(P,D,F))+tr(mm(S,D,S,F)))-2*tr(mm(P,D))*tr(mm(P,F))
    def form(A,x,y):
        return sum(xx*sum(a*yy for a,yy in zip(row,y) if a) for row,xx in zip(A,x))
    for M,x,g in ((D,features(s,d),1),(F,features(decode(T),f),12)):
        a=tr(mm(P,M,M))
        need(form(V,x,x)==h*g*g*(N*a-tr(mm(P,M))**2),'variance')
        need(form(L,x,x)==h*g*g*N*(a-tr(mm(S,M,S,M))),'skew')
    x,y=features(s,d),features(decode(T),f)
    need(form(W,x,y)+form(Z,x,y)==-h*12*cross,'mixed')
    print('VERIFIED four diagonal identities and',len(cross),'mixed target monomials')
if __name__=='__main__':
    verify_wy(sys.argv[1] if len(sys.argv)>1 else 'inputs/wy.json')
