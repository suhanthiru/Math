"""Enlarge the angular range of a three-point BV bound by exact subdivision.

This imports the authenticated original Nyam-Osor polynomial generator.
A second implementation in nearind.py has a separate construction.
No floating-point decision enters this test.
"""
import json,math,hashlib,sys,time,itertools,argparse
from pathlib import Path
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import numpy as np

ROOT=Path(__file__).resolve().parent
folder=ROOT/'data'/'contact'
cert=folder/'A4_N14_s1_3_d12_cert.json'
def require(b,msg):
    if not b:raise ArithmeticError(msg)
def SHA(f):return hashlib.sha256(f.read_bytes()).hexdigest()
require(SHA(cert)=='2bd6aaf7b2f9f5b5fb762c4389eed76ab3c7d2c1ccfa0027ea661606efe62821','certificate')
require(SHA(folder/'check_ct1.py')=='3d347663f18f089c4ed29e210bca922fabddc4fbeb403bbcd12f2cb6267814f0','generator')
sys.path.insert(0,str(folder))
import check_ct1 as ref

def polynomials():
    C=json.loads(cert.read_text())
    d=C['d'];n=C['n']
    require(n==4 and d==12 and F(C['s'])==F(1,3),'parameters')
    blocks=[[[F(x) for x in row] for row in M] for M in C['F']]
    B=[[F(x) for x in row] for row in C['B']]
    a=list(map(F,C['a']))
    obj=1+sum(a)+B[0][0]+sum(map(sum,blocks[0]))
    G=ref.bv_sum(n,d,blocks)
    pair=[F(0)]*(2*d+1)
    pair[0]=1+2*B[1][0]+B[1][1]
    for j,f in enumerate(a,1):
        for k,x in enumerate(ref.gegen_coeffs(j,n)):pair[k]+=f*x
    for (i,j,l),x in G.items():pair[i+j]+=3*x
    G[0,0,0]=G.get((0,0,0),F(0))+B[1][1]
    require(all(G.get(y)==c for m,c in G.items() for y in itertools.permutations(m)),'S3 symmetry')
    return obj,pair,G
def bern(degree,x0,x1):
    # Coefficients of (x0+(x1-x0)t)^j in the Bernstein basis of degree degree.
    # Build by the product formula with powers of the two endpoints.
    D=math.lcm(x0.denominator,x1.denominator)
    lo=int(x0*D);hi=int(x1*D)
    rows=[]
    L=math.lcm(*(comb(degree,a) for a in range(degree+1)))
    for i in range(degree+1):
        row=[]
        for j in range(degree+1):
            z=sum(comb(j,a)*comb(degree-j,i-a)*lo**(j-a)*hi**a for a in range(j+1) if 0<=i-a<=degree-j)
            row.append(z*D**(degree-j)*(L//comb(degree,i)))
        rows.append(row)
    return np.array(rows,dtype=object),L*D**degree
@lru_cache(None)
def half(d):
    U=np.zeros((d+1,d+1),dtype=object)
    for i in range(d+1):
        for j in range(i+1):U[i,j]=comb(i,j)<<(d-i)
    return U,U[::-1,::-1].copy()
def transform(A,X,q):
    Y=np.moveaxis(A,q,0)
    R=(X@Y.reshape(len(Y),-1)).reshape(Y.shape)
    return np.moveaxis(R,0,q)

def pairbound(pair,s):
    B,D=bern(len(pair)-1,F(1,3),s)
    return max(F(0),*(z/D for z in B@np.array(pair,dtype=object)))
def upper_arrays(G,eps,box,slim=True):
    det={(0,0,0):1,(1,1,1):2,(2,0,0):-1,(0,2,0):-1,(0,0,2):-1}
    d=max(max(x) for x in G)
    H=np.zeros((2,*([d+1]*3)),dtype=object)
    c=math.lcm(*(v.denominator for v in G.values()),eps.denominator)
    for m,v in G.items():H[(0,*m)]=int(c*v)
    H[0,0,0,0]-=int(c*eps)
    for m,v in det.items():H[(1,*m)]=v
    for axis,(x0,x1) in enumerate(box,1):
        T,L=bern(d,x0,x1)
        H=transform(H,T,axis)
    # Replace the thin first dimension by a linear interpolant to its two
    # endpoint Bernstein slices plus the maximum coefficientwise excess.
    if slim:
        Y=np.zeros((2,d+1,d+1),dtype=object)
        for i in range(1,d):
            Z=d*H[:,i]-(d-i)*H[:,0]-i*H[:,-1]
            Y=np.maximum(Y,Z)
        H=np.stack([d*H[:,0]+Y,d*H[:,-1]+Y],axis=1)
    return H

def face_bound(A):
    # If a nonnegative scalar multiple of the elevated determinant can
    # be added with all remaining coefficients nonpositive, then the
    # first polynomial is nonpositive on the feasible part of the box.
    g,d=A
    if g.max()<=0:return 1
    if d.max()<0:return 2
    p,q=0,1
    for a,b in zip(g.flat,d.flat):
        if a<=0:continue
        if b>=0:return 0
        if p*(-b)<a*q:p,q=a,-b
    for a,b in zip(g.flat,d.flat):
        if b>0 and a*q+b*p>0:return 0
    return 3

def certify(A,depthlim=30,budget=30000,wide=False,trace=False):
    counts=[0,0,0,0];maxdepth=0
    todo=[(A,'')]
    while todo:
        H,path=todo.pop()
        reason=face_bound(H)
        counts[reason]+=1
        if reason:continue
        depth=len(path)
        if depth>=depthlim or counts[0]>budget:
            print('unresolved path',path,'queue',len(todo),'counts',counts,flush=True)
            return False
        if trace and counts[0]%1000==0:print('progress',counts,len(todo),flush=True)
        ax=(depth%3+1) if wide else (depth%2+2)
        maxdepth=max(maxdepth,depth+1)
        for bit,T in enumerate(half(H.shape[ax]-1)):
            todo.append((transform(H,T,ax),path+str(bit)))
    print('box verified. splits, coefficient sign, exterior, det-adjusted',counts,'depth',maxdepth,flush=True)
    return True

def extension(data,s,slim=True,budget=5000,eps=None):
    obj,pair,G=data
    beta=pairbound(pair,s)
    residual=(15-obj-14*beta)/182
    print('s',s,'=',float(s),'pair excess <=',float(beta),'available triple budget',float(residual),flush=True)
    if residual<=0:return False
    if eps is None:eps=F(math.floor(residual*10**11)-1,10**11)
    require(eps>=0 and obj+14*beta+182*eps<15,'strict margin')
    print('epsilon',eps,'comparison',float(obj+14*beta+182*eps),flush=True)
    H=upper_arrays(G,eps,[(F(1,3),s),(F(-1),s),(F(-1),s)],slim)
    return certify(H,budget=budget,trace=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('increments',nargs='*',default=['1/1000000'])
    p.add_argument('--base',action='store_true')
    p.add_argument('--budget',type=int,default=5000)
    p.add_argument('--full',action='store_true')
    p.add_argument('--epsilon',type=F,help='nonnegative rational triple allowance')
    opt=p.parse_args()
    if opt.base:ref.check_certificate(cert,lambda *s:print(*s,flush=True))
    else:print('Assumes successful separate replay of the original certificate.')
    data=polynomials()
    print('base objective',data[0],'max per-variable degree',max(max(m) for m in data[2]))
    t0=time.monotonic()
    for r in opt.increments:
        s=F(1,3)+F(r)
        require(s>F(1,3) and s<1,'angle')
        ok=extension(data,s,not opt.full,opt.budget,opt.epsilon)
        print('PASS extended bound' if ok else 'no bound obtained',s,'elapsed',time.monotonic()-t0,flush=True)
        if len(opt.increments)==1:require(ok,'unresolved')
if __name__=='__main__':main()
