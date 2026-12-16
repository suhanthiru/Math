"""Rigorous Acb/Arb verifier. Input entries are exact base-10 values.
No input eigenvalue is silently discarded. Positivity follows from the Gram
construction. For zero-containing balls use monotonicity of -s log s.
All states here have two rows of three joint outcomes. Natural logarithms.
"""
import json
from pathlib import Path
from flint import arb, acb, acb_mat, ctx
import argparse

def require(p,why):
    if not p:raise ArithmeticError(why)

def contribution(x):
    require(x.is_finite() and not x<0,'invalid spectral enclosure')
    if x.is_zero():return arb(0)
    if x>0:return -x*x.log()
    b=x.abs_upper()
    require(b<arb(1)/4,'increase precision for small eigenvalue')
    return arb(0).union(-b*b.log())

def entropy(m):
    # The matrices are exactly Hermitian by construction. Acb computes
    # enclosures in C, whose real parts therefore suffice.
    v=m.eig(algorithm='rump',multiple=True)
    require(all(u.imag.contains(0) for u in v),'nonreal eigenvalue')
    require(sum(u.real for u in v).contains(1),'spectral trace')
    return sum(contribution(u.real) for u in v)

def evaluate(factor):
    re,im=factor['re'],factor['im']
    d=len(re);k=len(re[0])
    require(d==6 and len(im)==6 and k>0 and all(len(z)==k for z in re+im),'factor shape')
    W=[[acb(arb(x),arb(y)) for x,y in zip(xs,ys)] for xs,ys in zip(re,im)]
    M=[[sum(x*y.conjugate() for x,y in zip(r,u)) for u in W] for r in W]
    den=sum(M[j][j].real for j in range(d))
    require(den>0,'nonzero factor')
    G=[[z/den for z in row] for row in M]
    a=[[sum(G[3*i+t][3*j+t] for t in range(3)) for j in range(2)] for i in range(2)]
    b=[[G[i][j]+G[3+i][3+j] for j in range(3)] for i in range(3)]
    # For rectangular factors, W*W and WW* have the same nonzero spectrum.
    small=G if k>=d else [[sum(W[i][j].conjugate()*W[i][l] for i in range(d))/den
                          for l in range(k)] for j in range(k)]
    q=entropy(acb_mat(a))+entropy(acb_mat(b))-entropy(acb_mat(small))
    omega=acb(-1,arb(3).sqrt())/2
    basis=[[acb(int(i==j)) for j in range(6)] for i in range(6)]
    # Columns of F_2 tensor F_3, scaled by sqrt(6).
    basis2=[[(-1)**(i*j)*omega**((t*u)%3) for j in range(2) for u in range(3)]
            for i in range(2) for t in range(3)]
    def mi(vectors,c):
        p=[sum(G[i][j]*h[i].conjugate()*h[j] for i in range(d) for j in range(d)).real/c
           for h in vectors]
        require(sum(p).contains(1),'measurement table')
        row=[sum(p[:3]),sum(p[3:])]
        col=[p[j]+p[j+3] for j in range(3)]
        return sum(map(contribution,row+col))-sum(map(contribution,p))
    u=mi(basis,1);v=mi(basis2,6)
    return q,u,v,q-u-v

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--input',default='inputs/factors.json')
    p.add_argument('--bits',type=int,nargs='+',default=[256,384])
    p.add_argument('--also-reconstructed',action='store_true')
    args=p.parse_args()
    data=json.loads(Path(args.input).read_text(),parse_float=str)
    if args.also_reconstructed:
        for name in list(data):
            data[name+'-reconstructed']=json.loads(Path('inputs/'+name+'.json').read_text(),parse_float=str)
    old={}
    for bits in args.bits:
        ctx.prec=bits
        for name,row in data.items():
            h=evaluate(row['factor'])
            print(bits,name,'I(A:B), I_Q, I_R, G',*h,flush=True)
            require(h[-1]>0,'positive sign not certified')
            if name in old:require(all(z.overlaps(y) for z,y in zip(h,old[name])),'precision mismatch')
            old[name]=h
    print('VERIFIED all listed decimal Gram states have positive gaps')

if __name__=='__main__':main()
