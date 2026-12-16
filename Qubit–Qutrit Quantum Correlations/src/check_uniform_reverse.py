"""Check the reverse uniform-law certificate with integer interpolation
and fraction-free elimination. No third-party dependencies.
"""
import json
from itertools import combinations_with_replacement
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def require(x):
    if not x:raise ArithmeticError('reverse certificate failure')
def qp(H,x):
    require(len(H)==len(x))
    return sum(a*b*c for y,b in zip(H,x) for a,c in zip(y,x))
def pd(P):
    n=len(P)
    require(n and all(len(x)==n and all(type(y) is int for y in x) for x in P))
    require(P==[list(x) for x in zip(*P)])
    d=1
    while P:
        v=P[0][0];require(v>0)
        L=[]
        for r in P[1:]:
            row=[]
            for x,y in zip(r[1:],P[0][1:]):
                q,h=divmod(x*v-y*r[0],d)
                require(not h)
                row.append(q)
            L.append(row)
        P=L;d=v
    return n
def triples(n):
    for i,j in combinations_with_replacement(range(n),2):
        yield [int(k==i)+int(k==j) for k in range(n)]
def outer(x,y):
    return [a*b for a in x for b in y]
def check(r,z,case):
    J=r['blocks']
    h=r['h'];require(type(h) is int and h>0)
    a,b,c=z[:3],z[3:6],z[6:9]
    x,y=z[9:11];f=z[11:14]
    q=[];B=C=skew=cr=cost=0
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3
        p=a[i]**2+b[j]**2+c[j]**2+b[k]**2+c[k]**2
        q.append(p)
        s=b[i]*(a[j]+a[k])+b[j]*b[k]-c[j]*c[k]
        t=c[i]*(a[j]+a[k])-b[j]*c[k]-c[j]*b[k]
        B+=s;C+=t
        cr+=(s*x+t*y)*(f[j]+f[k])
        cost+=p*f[i]**2
        sr=(a[j]-a[k])*x+(b[k]-b[j])*x-(c[k]-c[j])*y+(f[k]-f[j])*b[i]
        si=(a[j]-a[k])*y-(b[k]-b[j])*y-(c[k]-c[j])*x+(f[k]-f[j])*c[i]
        si0=2*((b[j]-b[k])*y-(c[j]-c[k])*x)
        skew+=2*(sr**2+si**2)+si0**2
    target=h*(2*skew+21*cost-12*cr)
    t0,*t=r['mult']
    result=t0*((x*x-y*y)*B-2*x*y*C)+(x*B+y*C)*sum(m*n for m,n in zip(t,f))
    u1=[x*v for v in a]+[x*i-y*j for i,j in zip(b,c)]+outer(b,f)
    u2=[y*v for v in a]+[-x*j-y*i for i,j in zip(b,c)]+outer(c,f)
    v1=[x*i+y*j for i,j in zip(b,c)];v2=[y*i-x*j for i,j in zip(b,c)]
    v1+= [a[i]*f[j] for i in range(3) for j in range(3)
          if (i,j) not in [(0,1),(0,2)] and (not case or (i,j)!=(1,2))]
    if case:u1.pop();u2.pop()
    result+=qp(J[0],u1)+qp(J[0],u2)+qp(J[1],v1)+qp(J[2],v2)
    def piece(i,w):
        require(len(J[i])==1)
        return J[i][0][0]*(x*x+y*y)+qp(J[i+1],w)
    result+=(5*q[0]-11*(q[1]+q[2]))*piece(3,f[:1])
    if case:
        require(len(J)==7)
        result+=(q[1]-3*q[2])*piece(5,f[:2])
    else:
        require(len(J)==9)
        result+=(q[1]-q[2])*piece(5,f)+(3*q[2]-q[1])*piece(7,f)
    require(target==2*result)
def run():
    w=json.loads((ROOT/'inputs/uniform-reverse.json').read_text('ascii'))
    require(w['major']==[11,16] and w['cost']==[7,2] and w['edges']==[[0,1],[1,2],[1,1]])
    require(len(w['certs'])==2)
    for k,r in enumerate(w['certs']):
        require(len(r['mult'])==4 and all(type(x) is int for x in r['mult']))
        print('case',k,'denominator',r['h'],'positive pivots',[pd(P) for P in r['blocks']])
        n=0
        for L in triples(9):
            for M in triples(5):
                check(r,L+M,k);n+=1
        print(n,'checks passed')
if __name__=='__main__':run()
