"""Replay degree-eight nonimplication on the small rational support.
Uses integer Gram tests, a basis in the elementary symmetric functions
of the legs, and direct evaluation of the frozen blocks on frame pairs.
"""
import sys,json,gzip,hashlib,itertools
from pathlib import Path
from fractions import Fraction as F
import impactexact as ie
from degreeexact import objective, matrix
from math import comb
def family(d,full):
    for j in range(3 if full>=2 else 1):
        for m in range(4):
            if (d-j*3-m.bit_count())%2:continue
            for a in (range(2) if full else [1]):
                r=(d-j*3-m.bit_count())//2-a
                slots=[(p,q,l) for p in range(r+1) for q in range(r+1-p) for l in range(r+1)
                                         if p+q+2*l<=r]
                if slots:yield j,m,a,slots
def test(M):
    R=[list(map(F,B)) for B in M]
    for k in range(len(R)):
        for i in range(k):
            if R[k][i]!=R[i][k]:raise ValueError('asymmetry')
        if R[k][k]<=0:raise ArithmeticError('minor',k)
        for a in range(k+1,len(R)):
            v=R[a][k]/R[k][k]
            for b in range(k+1,len(R)):
                R[a][b]-=v*R[k][b]
def verify(cert,src):
    raw=Path(src).read_bytes()
    data=json.loads(raw)
    if data['digest']!=hashlib.sha256(gzip.decompress(Path(cert).read_bytes())).hexdigest():raise ArithmeticError('kernel')
    if data['d']!=8 or data['D']!=8 or data['full'] not in [0,1,2]:raise ValueError('input')
    rows=data['atoms']
    print('checking',hashlib.sha256(raw).hexdigest(),'triples',sum(len(X)==3 for w,X in rows),'four',sum(len(X)==6 for w,X in rows),flush=True)
    W=sum(w for w,X in rows);H=[]
    for mass,L in rows:
        if type(mass) is not int or mass<=0:raise ValueError('weight')
        G,D=matrix([F(v,8) for v in L])
        G=[[t*(8//D) for t in r] for r in G]
        for a,b in itertools.combinations(range(len(G)),2):
            others=[k for k in range(len(G)) if k!=a and k!=b]
            for x in others:
                y=others[0] if x==others[-1] else others[-1]
                t=G[a][b];u=G[a][x];v=G[b][x];r=G[a][y];s=G[b][y]
                # Twice the projected Gram entries from half-sums and half-differences.
                def dot(u,v,r,s,h):
                    return 2*(8-t)*(8+t)*h-(8-t)*(u+v)*(r+s)-(8+t)*(u-v)*(r-s)
                A=dot(u,v,u,v,8)
                C=dot(r,s,r,s,8)
                B=dot(u,v,r,s,G[x][y])
                H.append((t,u,v,r,s,mass,[1,B,3*B*B-A*C]))
    b0=sum((8-2*t)*t**4*(24+4*t)**2*(u-v)*(r-s)*mass for t,u,v,r,s,mass,Y in H)
    if b0>=0:raise ArithmeticError('h0 separation')
    print('normalized h0',F(b0,8**9*W),flush=True)
    n=0
    for j,m,a,T in family(8,data['full']):
        B=[[0]*len(T) for i in T]
        def leg(t,u,v):return [t**i*(u+v)**k*(u*v)**l*(u-v)**a for i,k,l in T]
        for t,u,v,r,s,mass,Y in H:
            p=leg(t,u,v);q=leg(t,r,s)
            f=mass*Y[j]*((8+t) if m&1 else 1)*((8-2*t) if m&2 else 1)
            for x,h in enumerate(p):
                g=h*f
                for y,b in enumerate(q):B[x][y]+=g*b
        test(B)
        print('positive block',j,m,a,len(T),flush=True)
        n+=1
    K=ie.load(cert);value=F(0)
    for i,(mass,L) in enumerate(rows,1):
        value+=mass*objective(K,[F(v,8) for v in L])
        if i%100==0:print('kernel eval',i,flush=True)
    value/=W
    if value<=0:raise ArithmeticError('kernel average')
    h=value*10**15//1
    if not h<value*10**15<h+1:raise ArithmeticError('strict')
    print('unscaled',h,h+1,'over 10^15')
    print('PASS rooted separation',n,'blocks',W,'mass')
if __name__=='__main__':verify(*sys.argv[1:])
