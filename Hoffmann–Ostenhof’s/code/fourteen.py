"""Exact verifier for the restrictions on an unexposed circuit of length 14.

No solver or numerical linear algebra is used. The data give a
six-parameter solution of the signed equations, together with integer
separating functions for the sets of possible circuit switches.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import json

FILE=Path('certificates/fourteen.json')
SCALE=1854040
TOTAL=(162,1837,-26,1864,1754,877)
BOUND=(32,27,17,29,37,47)
UNIT=30720

def need(p,*msg):
    if not p:raise ValueError(msg)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def norm(s):
    t={}
    return ''.join(str(t.setdefault(x,len(t))) for x in s)

def words():
    for d in product((1,2),repeat=12):
        a=[0,1]
        for v in d:a.append((a[-1]+v)%3)
        if a[-1]:yield ''.join(map(str,a))

def shift(s):
    return norm(s[1:]+s[:1])

@lru_cache(None)
def canon(s):
    return min(norm(t[i:]+t[:i]) for t in (s,s[::-1]) for i in range(14))

def at0(w):
    return sum(1<<j for j,v in enumerate(w) if v==w[0]),1 if w[1]==w[-1] else -1

def orbit_list():
    seen=set()
    for w in words():
        if w in seen:continue
        t=[];u=w
        while u not in seen:
            seen.add(u);t.append(u);u=shift(u)
        need(u==w and 14%len(t)==0)
        yield t
    need(len(seen)==2731)

def ranks():
    # x(Rw) = z*x(w). An orbit contributes one column exactly when
    # z to its length is one. Equations at 0 represent all translates.
    p=127
    O=list(orbit_list())
    data=[]
    for z in range(1,p):
        if pow(z,14,p)!=1:continue
        piv={};N=0
        for L in O:
            if pow(z,len(L),p)!=1:continue
            N+=1
            a={}
            for j,w in enumerate(L):
                m,s=at0(w)
                a[m]=(a.get(m,0)+s*pow(z,j,p))%p
            while a:
                k=min(a);c=a[k]
                if not c:
                    del a[k];continue
                if k not in piv:
                    inv=pow(c,-1,p)
                    piv[k]={i:v*inv%p for i,v in a.items() if v}
                    break
                for i,v in piv[k].items():
                    a[i]=(a.get(i,0)-c*v)%p
        data.append([z,N,len(piv)])
    need(len(data)==14 and sum(q for z,q,r in data)==2731)
    need(sum(r for z,q,r in data)==2725 and data[0][1]-data[0][2]==6,'ranks',data)
    print('Ranks mod 127 [root, columns, rank]',data,flush=True)
    return data

def verify_basis(H):
    W=list(words())
    need(len(W)==len(set(W))==2731)
    need(set(H)==set(map(canon,W)) and len(H)==133)
    need(all(len(r)==6 and all(type(x) is int for x in r) for r in H.values()))
    sums=defaultdict(lambda:[0]*6)
    total=[0]*6;used=Counter()
    for w in W:
        z=H[canon(w)]
        m,sign=at0(w)
        for i,k in enumerate(z):
            sums[m][i]+=sign*k
            total[i]+=k
        if m.bit_count()==2:
            j=m.bit_length()-1
            d=min(j,14-j);used[d]+=1
            need(list(z)==[SCALE*int(e==d) for e in range(2,8)],'pair',w)
    need(len(sums)==233 and not any(any(x) for x in sums.values()))
    need(set(used)==set(range(2,8)))
    need([z*46351 for z in total]==[a*SCALE*15360 for a in TOTAL],'class size',total)
    print('All six basis vectors annihilated. Pair coordinates and class size verified.')

def eg(a,b):
    if b==0:return abs(a),1 if a>0 else -1,0
    g,u,v=eg(b,a%b)
    return g,v,u-(a//b)*v

def lattice(H):
    # Start with arbitrary integer coordinates. Intersect the row
    # lattice with each congruence H[w]*x = 0 modulo SCALE.
    B=[[int(i==j)for i in range(6)] for j in range(6)]
    def reduce(i,j,a,b):
        if not b:return
        g,u,v=eg(a,b)
        need(g>0 and a*u+b*v==g and a%g==b%g==0)
        R,T=B[i],B[j]
        B[i]=[u*x+v*y for x,y in zip(R,T)]
        B[j]=[(a*y-b*x)//g for x,y in zip(R,T)]
    index=1
    def intersect(h,mod):
        nonlocal index
        for j in range(1,6):
            reduce(0,j,dot(h,B[0])%mod,dot(h,B[j])%mod)
        need(all(dot(h,r)%mod==0 for r in B[1:]))
        step=mod//gcd(mod,dot(h,B[0]))
        B[0]=[a*step for a in B[0]]; index*=step
        # Unimodular operations to keep the integers small.
        for i in range(6):
            for j in range(i+1,6):reduce(i,j,B[i][i],B[j][i])
            if B[i][i]<0:B[i]=[-x for x in B[i]]
            for j in range(i):
                t=B[j][i]//B[i][i]
                B[j]=[x-t*y for x,y in zip(B[j],B[i])]
    for h in H.values():intersect(h,SCALE)
    need(all(dot(h,b)%SCALE==0 for h in H.values() for b in B))
    need(index==59329280 and all(x%2==0 for b in B for x in b),'lattice',B)
    sizes=[15360*dot(TOTAL,b) for b in B]
    need(all(x%46351==0 for x in sizes) and gcd(*sizes)==46351*UNIT)
    print('Index',index,'class-size gcd',UNIT,'basis',B)
    # A single integral congruence on six distinct five-run masks
    # doubles this lattice. Verify each sum on all 31 possible cubes.
    before=[v[:] for v in B]
    f=[3,3,1,1,1,3,3,1,2,0,2,0,0,0,0,0]
    need(len(cubes(5))==31 and all(sum(f[i] for i in c)%4==0 for c in cubes(5)))
    for m in ['10100100100100','10100100101000','10100101001000',
              '10101001001000','10101001010000','10101010001000']:
        need(m in set(masks()) and m.count('1')==5)
        X=[H[s] for s in strings(m)]
        z=[dot(f,b) for b in zip(*X,strict=True)]
        intersect(z,SCALE*4)
    need(index==59329280*64 and B==[[2*y for y in v] for v in before])
    need(all(dot(h,b)%(2*SCALE)==0 for h in H.values() for b in B))
    print('After the cube congruence each word count is even and the class-size gcd is',2*UNIT)

def partitions(k):
    # Proper partitions of the k runs. Blocks numbered in encounter order.
    def rec(p):
        if len(p)==k:
            if p[-1]!=p[0]:yield p
            return
        for a in range(max(p)+2):
            if a!=p[-1]:yield from rec(p+[a])
    yield from rec([0])

@lru_cache(None)
def cubes(k):
    out=set()
    for P in partitions(k):
        l=max(P)+1
        flips=[]
        for flags in range(1<<(l-1)):
            flips.append(sum(1<<(j-1) for j in range(1,k)
                             if P[j] and (flags>>(P[j]-1))&1))
        for v in range(1<<(k-1)):
            out.add(tuple(sorted(v^f for f in flips)))
    return sorted(out)

def masks():
    for n in range(1,1<<14,2):
        if n&8192 or n&(n<<1) or n.bit_count()<2:continue
        s=''.join(str(n>>j&1) for j in range(14))
        if s==max(t[i:]+t[:i] for t in [s,s[::-1]] for i in range(14)):
            yield s

def strings(m):
    # Mark color 0. Start the first run with 2. Subsequent runs can
    # start either way, indexed in order by the bits from low to high.
    L=[j for j,x in enumerate(m) if x=='1']+[14]
    for v in range(1<<(len(L)-2)):
        x=''
        for i,j in enumerate(L[:-1]):
            x+='0'+''.join(str(1+(((2*v>>i)^(a-j))&1)) for a in range(j+1,L[i+1]))
        yield canon(x)

def constraint(H,rows):
    # Each row is an integer function on a fixed mask. A full orbit of
    # switches can occur with multiplicity, so sum with multiplicity.
    a=[0]*6
    for m,f in rows.items():
        need(m in set(masks()),m)
        k=m.count('1')
        need(len(f)==1<<(k-1) and all(type(z) is int for z in f))
        need(all(sum(f[i] for i in group)>=0 for group in cubes(k)),m)
        for t,w in zip(f,strings(m),strict=True):
            for i,x in enumerate(H[w]):a[i]+=t*x
    return a

def half_vectors(r):
    # m_d = 2 z_d. The total equation solves for 2 z_6 + z_7.
    Z=[r*v//2 for v in BOUND]
    for a,b,c in product(*(range(t+1)for t in Z[:3])):
        p=46351*r-162*a-1837*b+26*c
        d0=(p*pow(1864,-1,877))%877
        for d in range(d0,Z[3]+1,877):
            q=(p-1864*d)//877
            for e in range(max(0,(q-Z[5]+1)//2),min(Z[4],q//2)+1):
                yield (a,b,c,d,e,q-2*e)

def candidates(H,r):
    # Check all the word multiplicities including their denominators.
    R=sorted(set(map(tuple,H.values())))
    for z in half_vectors(r):
        v=[2*u for u in z]
        need(dot(TOTAL,v)==2*46351*r)
        if all((u:=dot(h,v))>=0 and u%SCALE==0 for h in R):yield v

def verify():
    d=json.loads(FILE.read_bytes())
    H=d['basis']
    ranks();verify_basis(H);lattice(H)
    need(len(list(masks()))==47)
    print('Numbers of possible cubes for 2..7 runs',[len(cubes(i)) for i in range(2,8)])
    # Each target is a coefficient vector b. The stored combination
    # yields a <= (positive scalar)*b coordinatewise, so b.m >= 0.
    rows=d['bounds']
    need(set(rows)==set(goals()))
    for k,b in goals().items():
        C=rows[k]; a=constraint(H,C['weights'])
        t=C['scale']
        need(type(t) is int and t>0 and all(x<=t*y for x,y in zip(a,b)),k,a,b,t)
    print('Verified',len(rows),'inequalities.')
    cuts=[constraint(H,z)for z in d['exclusions']]
    for r in (1,2):
        V=list(candidates(H,r))
        need(len(V)==(1 if r==1 else 10),V)
        need(all(any(dot(a,v)<0 for a in cuts) for v in V),'small case',r)
        print('class size',2*UNIT*r,'excluded all',len(V),'possible halved solutions')
    print('Class size is at least',6*UNIT,'up to names.')
    print('All tests for length fourteen passed.')

def goals():
    # T/30720 = TOTAL.m / 92702. Each bound is b.m >= 0.
    e=[[int(i==j)for i in range(6)]for j in range(6)]
    upper={f'upper_{j+2}':[BOUND[j]*t-92702*x for t,x in zip(TOTAL,e[j])]
           for j in range(6)}
    lower={key:[185404*int(str(j+2) in key)-t for j,t in enumerate(TOTAL)]
           for key in REQUIRED}
    return {**upper,**lower}

REQUIRED=['3','24','25','26','27','45','46','47','56','57','67']
if __name__=='__main__':verify()
