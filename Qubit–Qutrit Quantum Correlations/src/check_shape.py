"""Exact coefficient and characteristic polynomial checks for
the separated-scores bound. Uses the Fourier encoding from check_covariance.
"""
from check_covariance import *
def verify_shape(path):
    data=Path(path).read_bytes()
    print(path,hashlib.sha256(data).hexdigest(),flush=True)
    cert=json.loads(data)
    h,G=cert['denominator'],cert['gram']
    need(type(h) is int and h>0,'denominator')
    need(len(G)==99 and all(len(r)==99 and all(type(v) is int for v in r) for r in G),'integer matrix')
    J=fmpz_mat(G)
    need(J==J.transpose(),'symmetry')
    cp=(-J).charpoly()
    need(len(cp.coeffs())==100 and all(v>0 for v in cp.coeffs()),'spectral test')
    print('exact positive definite rank 99',flush=True)
    R=fmpz_mpoly_ctx.get([f's{k}' for k in range(9)]+['d0','d1'])
    v=list(R.gens())
    s=v[:9];d=v[9:]+[0]
    S=encode(s)
    U=mat(lambda i,j:[(2,0),(-1,1),(-1,-1)][(i*j)%3])
    need(mm(adj(U),U)==diag([12]*3),'normalization')
    T=decode(mm(adj(U),S,U)) # times 12
    D=diag(d)
    f=[-17,3,17]
    F=mm(U,diag(f),adj(U)) # times 12
    x=features(s,d)
    y=[T[i]*T[j] for i,j in combinations_with_replacement(range(9),2) if j>=3] # times 144
    P=mm(S,S)
    N=tr(P)
    a=tr(mm(P,D,D))
    var=N*a-tr(mm(P,D))**2
    skew=N*(a-tr(mm(S,D,S,D)))
    loss=N*(tr(mm(P,F,F))-tr(mm(S,F,S,F))) # times 144
    cross=N*(2*tr(mm(P,D,F))+tr(mm(S,D,S,F)))-3*tr(mm(P,D))*tr(mm(P,F))
    def q(A,x,y):
        return sum(xx*sum(z*yy for z,yy in zip(row,y) if z) for xx,row in zip(x,A))
    need(129*q([r[:60] for r in G[:60]],x,x)==h*(471*var+86*skew),'variance and skew')
    need(q([r[60:] for r in G[:60]],x,y)==-4*h*cross,'mixed')
    need(867*q([r[60:] for r in G[60:]],y,y)==h*144*560*loss,'Fourier skew')
    print('VERIFIED three homogeneous identities;',len(cross),'mixed target monomials')
if __name__=='__main__':
    verify_shape(sys.argv[1] if len(sys.argv)>1 else 'inputs/shape.json')
