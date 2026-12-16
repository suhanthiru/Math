"""Pure Python proof of the qutrit peak test. Use integer complex pairs
and interpolation in each group. No floating point operations or packages.
"""
from itertools import combinations_with_replacement as combos
from pathlib import Path
from fractions import Fraction as F
from argparse import ArgumentParser
import json

def need(q,msg):
    if not q:raise ArithmeticError(msg)
def pd(A):
    n=len(A)
    need(n and all(len(r)==n and all(type(u) is int for u in r) for r in A),'integer matrix')
    need(A==[list(u) for u in zip(*A)],'symmetry')
    h=1
    B=[r[:] for r in A]
    for k in range(n):
        a=B[k][k]
        need(a>0,('nonpositive pivot',k))
        for i in range(k+1,n):
            for j in range(k+1,i+1):
                m,z=divmod(a*B[i][j]-B[i][k]*B[j][k],h)
                need(z==0,'pivot divisibility')
                B[i][j]=m
        h=a
    return n
def quad(A,z):
    need(len(A)==len(z),'length')
    p=[(i,x) for i,x in enumerate(z) if x]
    return sum(a*b*A[i][j] for i,a in p for j,b in p)
def features(n):
    # Pair conjugate indices. Pick the monomial with smaller descending
    # tuple of letter indices as representative when the charge is zero.
    star=(0,1,2,6,7,8,3,4,5,10,9,11,12)
    q=(0,0,0,1,1,1,-1,-1,-1,1,-1,0,0)
    U=[];V=[];W=[]
    for j in range(9,13):
        for c in combos(range(9),n):
            if j>10 and not any(i==j-10 or i>=3 and (i%3!=j-10) for i in c):
                continue
            w=c+(j,)
            k=sum(q[x] for x in w)%3
            if k==1:W.append(w)
            if k==0:
                a=w[::-1]
                b=tuple(sorted((star[i] for i in w),reverse=True))
                if a==b:U.append((w,1))
                elif a<b:
                    U.append((w,2))
                    V.append(w)
    return U,V,W
def cprod(x,w):
    a,b=1,0
    for i in w:
        u,v=x[i];a,b=a*u-b*v,a*v+b*u
    return a,b
def evaluate(x,feat,A):
    U,V,W=feat
    z=[cprod(x,w) for w in W]
    return (quad(A[0],[cprod(x,w)[0]*m for w,m in U])+
           quad(A[1],[2*cprod(x,w)[1] for w in V])+
           quad(A[2],[h for h,_ in z])+quad(A[2],[h for _,h in z]))
def read(file):
    w=json.loads(Path(file).read_text('ascii'))
    p=F(w['peak']);k=F(w['cost'])
    need(0<p<1 and 0<k<=F(157,43) and w['second'] is False and
             isinstance(w['h'],int) and w['h']>0,'parameters')
    need(len(w['blocks'])==6,'count')
    print('peak',p,'cost',k,'scale',w['h'])
    print('numbers of positive pivots',[pd(m) for m in w['blocks']])
    return p,k,w['h'],w['blocks']
def point(v,g):
    A=v[:3];B=v[3:6];C=v[6:9]
    x,y=g[:2];f=[0]+g[2:]
    z=[(t,0) for t in A]+list(zip(B,C))+list(zip(B,[-t for t in C]))+[(x,y),(x,-y),(f[1],0),(f[2],0)]
    q=[];cost=cr=m=0
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3
        q.append(A[i]**2+B[j]**2+C[j]**2+B[k]**2+C[k]**2)
        r=B[i]*(A[j]+A[k])+B[j]*B[k]-C[j]*C[k]
        s=C[i]*(A[j]+A[k])-B[j]*C[k]-C[j]*B[k]
        a=r*x+s*y
        cr+=a*(f[j]+f[k]);m+=2*a
        u=(A[j]-A[k])*x+(B[k]-B[j])*x-(C[k]-C[j])*y+(f[k]-f[j])*B[i]
        w=(A[j]-A[k])*y-(C[k]-C[j])*x-(B[k]-B[j])*y+(f[k]-f[j])*C[i]
        h=(C[j]-C[k])*x-(B[j]-B[k])*y
        cost+=2*(u*u+w*w)+4*h*h
    N=sum(q)
    E=sum(a*b for a,b in zip(q,f))
    V=N*sum(a*b*b for a,b in zip(q,f))-E*E
    return z,N,q[0],N*cost-6*(N*cr-E*m),3*V

def run(file):
    p,k,h,A=read(file)
    H1=features(1);H2=features(2)
    count=0
    for m in combos(range(9),4):
        v=[m.count(i) for i in range(9)]
        for t in combos(range(4),2):
            g=[t.count(i) for i in range(4)]
            z,N,u,w,c=point(v,g)
            l=p.denominator*u-p.numerator*N
            r=evaluate(z,H2,A[:3])+l*evaluate(z,H1,A[3:])
            need(k.denominator*r==h*(w*k.denominator+c*k.numerator),('identity',m,t))
            count+=1
    print(count,'integer tests passed')
if __name__=='__main__':
    arg=ArgumentParser()
    arg.add_argument('file',nargs='?',default=Path(__file__).resolve().parents[1]/'inputs/peak.json')
    run(arg.parse_args().file)
