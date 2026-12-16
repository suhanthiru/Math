"""Second implementation of the integer part of the five-party proof.
No compiler or external modules required. This uses integer minors and
modular elimination independently of the C++ adjugate calculation.
"""
from itertools import product
from math import gcd
from pathlib import Path
import time,sys
from verify import require
from five_proof import dot

def determinant(a):
    # Euclid on two rows of the first column, expanding down the last.
    a=[list(x) for x in a];sgn=1;res=1
    for k in range(len(a)):
        for j in range(k+1,len(a)):
            while a[j][k]:
                q=a[k][k]//a[j][k]
                a[k],a[j]=a[j],[x-q*y for x,y in zip(a[k],a[j])]
                sgn=-sgn
        res*=a[k][k]
    return sgn*res

def residues(rows,d):
    # Solve rows^T c = 0 mod d. When a prime divides all remaining
    # candidates for a pivot, try all values of the free variables.
    a=[list(r) for r in zip(*rows)]
    u=list(range(16));k=0
    while k<16:
        p=next(((i,j) for i in range(k,16) for j in range(k,16) if gcd(d,a[i][j])==1),None)
        if p is None:break
        i,j=p
        a[i],a[k]=a[k],a[i]
        if j!=k:
            for r in a:r[j],r[k]=r[k],r[j]
            u[k],u[j]=u[j],u[k]
        b=pow(a[k][k],-1,d)
        a[k][k:]=[(x*b)%d for x in a[k][k:]]
        for i in range(k+1,16):
            c=a[i][k]%d
            if c:a[i][k:]=[(x-c*y)%d for x,y in zip(a[i][k:],a[k][k:])]
        k+=1
    require(k>=12,'unexpected number of free variables')
    for f in product(range(d),repeat=16-k):
        if not any(f):continue
        if any(dot(r[k:],f)%d for r in a[k:]):continue
        x=[0]*k+list(f)
        for i in reversed(range(k)):
            x[i]=-dot(a[i][i+1:],x[i+1:])%d
        z=[0]*16
        for j,v in zip(u,x):z[j]=v
        require(all(dot(z,r)%d==0 for r in zip(*rows)),'remainder not in lattice')
        yield z

def run(file='tmp/five_cells.txt'):
    t=time.monotonic()
    stream=iter(map(int,Path(file).read_text().split()))
    def row(k):return tuple(next(stream) for _ in range(k))
    m,r,it=row(3)
    require((m,r,it)==(357,2252,15),'scope')
    V=[row(16) for _ in range(m)]
    H=[row(16) for _ in range(r)]
    # Arithmetic in base 65536. Each column has one digit per inequality.
    # The highest bit of each digit is a guard for simultaneous comparisons.
    A=[]
    for v in V:
        q=[dot(h,v) for h in H]
        require(min(q)>=0 and max(q)<=16,'costs')
        A.append(int.from_bytes(b''.join(x.to_bytes(2,'little') for x in q),'little'))
    guard=int.from_bytes(b'\x00\x80'*r,'little')
    comp={d:[guard-d*x for x in A] for d in range(2,8)}
    totals=[0,0,0,0,0]
    for _ in range(it):
        kind,k,ny,nt=row(4);y=row(ny)
        h=H[k];j=next(i for i,v in enumerate(h) if v)
        for cell in range(nt):
            g=row(15)
            T=[V[i] for i in g]
            require(all(dot(x,h)==0 for x in T),'face')
            minor=abs(determinant([v[:j]+v[j+1:] for v in T]))
            a,b=divmod(minor,abs(h[j]))
            require(a>0 and b==0,'base minor')
            for i in y:
                d=a*dot(h,V[i])
                require(1<=d<=7,'unexpected index')
                totals[0]+=1;totals[1]+=d;totals[3]=max(totals[3],d)
                if d==1:continue
                count=0
                for z in residues(T+[V[i]],d):
                    cost=sum(x*A[p] for p,x in zip(g+(i,),z) if x)
                    # 16 coordinates times at most 6 times at most 16 is 1536.
                    # After adding guard minus d times a generator evaluation,
                    # every digit is between 32768-112 and 32768+1536.
                    require(any((cost+u)&guard==guard for u in comp[d]),'no subtraction')
                    ht=sum(x*V[p][-1] for p,x in zip(g+(i,),z))//d
                    totals[4]=max(totals[4],ht)
                    count+=1
                require(count==d-1,'wrong residue count')
                totals[2]+=count
        print(kind,totals,'s',round(time.monotonic()-t,2),flush=True)
    require(next(stream,None) is None,'extra data')
    require(totals==[201580,339563,137983,7,13],'scope')
    return totals
if __name__=='__main__':run(*sys.argv[1:])
