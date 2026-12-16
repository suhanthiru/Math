"""Integer replay for all path lengths h>=6 simultaneously.
Check the affine lower bound and a polynomial list distribution.
Separate input and certificate size from n=3*h+4. No external packages.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json

def need(t,*msg):
    if not t:raise ValueError(msg)

def add(u,v):
    return tuple((u[i] if i<len(u) else 0)+(v[i] if i<len(v) else 0)
                 for i in range(max(len(u),len(v))))
def mul(u,v):
    if type(v)==int:v=(v,)
    s=[0]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):s[i+j]+=a*b
    return tuple(s)

def run():
    data=json.loads(Path('cert/conditional_family.json').read_text())
    e=[tuple(x) for k in ('outer','inside') for x in data[k]]
    R=data['patterns'];q=data['mass']
    need(e==[(0,1,3),(0,2,1),(0,4,2),(0,5,5),(0,6,1),
             (3,6,4),(1,6,1),(2,5,1),(1,3,2),(2,4,4),(1,2,6),(3,4,6),(5,6,6)])
    need(R==[[0,0,1,1,0],[0,1,0,0,1],[2,0,0,2,0]] and q==[4,2,3])
    for u in range(7):
        need(sum(k for a,b,k in e if u in (a,b))==12)
    each=lambda I:sum(w for (u,v,w) in e if (u in I)!=(v in I))
    for m in range(1,64):need(each({1+i for i in range(6) if m>>i&1})>=12)
    for I in ({1,2},{3,4},{5,6},{1,2,3,4}):need(each(I)==12)
    for j,E in enumerate(e[:5]):need(sum(z*x[j] for z,x in zip(q,R))==2*E[2])
    for b in range(32):
        odd=sum(z*(sum(a for j,a in enumerate(x) if b>>j&1)%2) for z,x in zip(q,R))
        need(odd<=6 and (b not in (7,24) or odd==6))
    def connected(i,row):
        adj=[[] for _ in range(7)]
        degree=[0]*7
        for (a,b,_),w in zip(e,R[i]+list(row)):
            degree[a]+=w;degree[b]+=w
            if w:adj[a].append(b);adj[b].append(a)
        if any(d%2 for d in degree):return False
        V={0}
        for _ in range(6):V.update(w for v in list(V) for w in adj[v])
        return len(V)==7
    cases=tight=0
    for i in range(3):
        for row in product(range(3),repeat=8):
            if not connected(i,row):continue
            cases+=1
            k=row[0];s=sum(row[1:5])
            slope=s+sum(2 if w==0 else w for w in row[5:])
            intercept=2*k+s-2*row[5:].count(0)
            need(slope>=6 and 6*slope+intercept>=38+(i==1))
            tight+=slope==6 and intercept==2+(i==1)
    # t=h-6. Use all coefficients, including leading ones at infinity.
    P=tuple(map(Q,data['multiplier']))
    need(P[0]>0 and min(P)>=0 and P[-1]>0)
    D=mul(P,(172,26));N=mul(P,(172,27))
    totals=[(0,)]*3
    loads=[(0,)]*8
    for i,row,w in data['rows']:
        need(0<=i<3 and len(row)==8 and all(type(x)is int and x in (0,1,2) for x in row))
        need(connected(i,row),'disconnected or odd')
        W=tuple(map(Q,w));need(len(W)==len(D) and min(W)>=0)
        totals[i]=add(totals[i],W)
        for j,k in enumerate(row):
            if j<5:cost=k
            elif k==0:cost=(10,2)
            else:cost=(6*k,k)
            loads[j]=add(loads[j],mul(W,cost))
    for j,w in enumerate(q):need(totals[j]==mul(D,w))
    for j,(_,_,w) in enumerate(e[5:]):
        desire=mul(N,2*w)
        if j>=5:desire=mul(desire,(6,1))
        need(loads[j]==desire,'load',j,loads[j],desire)
    # Also verify the total dual budget and objective coefficients.
    # k has price 2, a,b,c,d price h+1, each segment price 1.
    cost=add(add((16,),mul((7,1),16)),mul((6,1),36))
    lower=add(mul((38,6),9),(2,))
    need(cost==(344,52) and lower==(344,54))
    print('CONDITIONAL_OK cuts=63 masks=32 reduced=%d equality=%d weights=%d degree=%d factor=(27h+10)/(26h+16)'%
          (cases,tight,len(data['rows']),len(D)-1))
    print('Coefficients in powers of h-6 with common scale 30')
    for i,v,w in data['rows']:
        raw=[Q(z)*30 for z in w]
        if all(z.denominator==1 for z in raw):print('ABC'[i],''.join(map(str,v)),*map(int,raw))
if __name__=='__main__':run()
