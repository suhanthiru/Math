"""Independent interval replay of all one-binary/one-ternary probes.
Only exact base-10 optimization coordinates and angles are inputs.
Hermitian spectral projectors are R (column) times L (row) from Acb.
Analytic unbiased readout eigenvectors include the degenerate endpoint.
"""
from flint import arb,acb,acb_mat,ctx
from interval_gram import contribution,entropy,require
import json, argparse
from check_plane_examples import adj, trace, eye, char_entropy
from itertools import product

def spectrum(M):
    vals,L,R=M.eig(left=True,right=True,algorithm='rump')
    require(all(t.real>0 and t.imag.contains(0) for t in vals),'positive simple spectrum')
    n=len(vals)
    proj=[acb_mat([[R[i,k]*L[k,j] for j in range(n)] for i in range(n)]) for k in range(n)]
    return list(zip([v.real for v in vals],proj))

def mean(x,y):
    if (x-y).contains(0):return x.union(y)
    return (x-y)/(x.log()-y.log())

def block(A,B,C):
    return acb_mat([[A[i,j] if i<3 and j<3 else B[i-3,j-3] if i>=3 and j>=3 else
              C[min(i,j),max(i,j)-3].real for j in range(6)] for i in range(6)])
def kfun(x,z):
    return char_entropy(x)+char_entropy(z)-char_entropy((x*x+z*z).sqrt())-arb(2).log()

def arbsingle(row,bits=288):
    ctx.prec=bits
    v=[arb(z) for z in row['v']]
    t=arb(row['t'])
    A=acb_mat(3,3,v[:9]);B=acb_mat(3,3,v[9:18])
    I=eye(3)
    P=A*adj(A)+I/10**11
    Q=B*adj(B)+I/10**11
    norm=trace(P+Q)
    P=P/norm;Q=Q/norm
    beta=P+Q;H=P-Q
    x=trace(H)
    a=(t/2).cos_pi()/arb(2).sqrt()
    b=(t/2).sin_pi()/arb(2).sqrt()
    F=acb_mat([[0,1,0],[1,a,b],[0,b,-a]])
    if t.is_zero():
        R=acb_mat([[1,1,1],[arb(2).sqrt(),-1/arb(2).sqrt(),-1/arb(2).sqrt()],
                   [0,(arb(3)/2).sqrt(),-(arb(3)/2).sqrt()]])/arb(3).sqrt()
    else:
        r=[arb(2).sqrt()*(t/6+arb(2*i)/3).cos_pi() for i in range(3)]
        R=acb_mat([[1,1,1],r,[(l*l-1-a*l)/b for l in r]])/arb(3).sqrt()
    require((adj(R)*R-I).contains(acb_mat(3,3)),'MUB completion')
    require(all((adj(R)*F*R)[i,j].contains(0) for i in range(3) for j in range(3) if i!=j),'score')
    W=spectrum(beta)
    metric=sum(trace(U*H*V*H)/mean(g,h) for (g,U),(h,V) in product(W,repeat=2))
    f=trace(beta*F)
    loss=metric-x*x-(trace(H*F)-f*x)**2/(trace(beta*F*F)-f*f)
    E=acb_mat([[1,0,0],[0,0,0],[0,0,0]])
    D=[E,I-E]
    p=[trace(beta*d) for d in D]
    xs=[trace(H*d)/w for d,w in zip(D,p)]
    zs=[z*((1-y*y)/(1+z*z)).sqrt() for y,z in zip(xs,v[18:])]
    z=sum(y*w for y,w in zip(zs,p))
    tg=[s.atanh()/s if not s.contains(0) else arb(1).union((1-s*s).abs_lower()**-1) for s in xs]
    pa,qm=spectrum(P),spectrum(Q)
    def omega(d):
        return sum((U*d*V*mean(g,h) for (g,U),(h,V) in product(pa,qm)),acb_mat(3,3))
    C0=[omega(d) for d in D]
    kernel=acb_mat([[2*trace(d*c) for c in C0] for d in D])
    col=acb_mat([[w*y] for w,y in zip(p,zs)])
    weights=kernel.solve(col)
    C=C0[0]*weights[0,0]+C0[1]*weights[1,0]
    require(all(z.imag.contains(0) for z in C.entries()),'real matrix')
    R0=trace(adj(weights)*col)-sum(w*u*y*y for w,u,y in zip(p,tg,zs))
    E0=2*(sum(w*kfun(y,r) for y,r,w in zip(xs,zs,p))-kfun(x,z))
    lower=loss+R0+E0
    rho=block(P,Q,C)
    lam=[v.real for v in rho.eig(algorithm='rump',multiple=True)]
    if min(lam)<0:return lower,None,min(lam)
    require(min(lam)>0,'joint eigenvalue isolation')
    sa=char_entropy((x*x+z*z).sqrt())
    sb=entropy(beta)
    iq=char_entropy(z)-sum(w*char_entropy(s) for w,s in zip(p,zs))
    sbx=adj(R)*beta*R
    hx=adj(R)*H*R
    ir=char_entropy(x)-sum(sbx[i,i].real*char_entropy(hx[i,i].real/sbx[i,i].real) for i in range(3))
    gap=sa+sb-sum(map(contribution,lam))-iq-ir
    return lower,gap,min(lam)

def verify(src,dest):
    n=phys=lowneg=directneg=both=0
    least=None;leastgap=None
    with open(src) as ss,open(dest,'w') as dd:
        for k,line in enumerate(ss):
            r=json.loads(line,parse_float=str)
            lo,gap,m=arbsingle(r)
            if lo.contains(0) or (gap is not None and gap.contains(0)):
                lo,gap,m=arbsingle(r,512)
            print(k+1,r['k'],r['t'],lo.str(18),m.str(18),gap.str(18) if gap is not None else 'unphysical',file=dd)
            n+=1
            lowneg+=int(float(r['score'])<0.)
            directneg+=int(float(r.get('direct') or 0)<0.)
            require(lo>0,('relaxation',k+1,lo))
            least=lo if least is None else min(least,lo)
            if gap is not None:
                phys+=1
                require(gap>0,('direct',k+1,gap))
                leastgap=gap if leastgap is None else min(leastgap,gap)
                both+=int(float(r.get('direct') or 0)<0.)
    print('replayed',n,'positive definite',phys,'nonpositive matrices',n-phys)
    print('binary64 negative lower',lowneg,'negative grouped direct',directneg,'including positive definite',both)
    print('least lower, least actual gap',least,leastgap)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--infile',default='results/single.jsonl')
    a.add_argument('--out',default='results/single-enclosures.txt')
    args=a.parse_args()
    verify(args.infile,args.out)
