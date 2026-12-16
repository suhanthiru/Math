"""A rooted instance of the circuit construction, including actual connectors.
Use a small linear space of phases with all prescribed local marginal laws.
For the coordinate source see the reference to Van Maldeghem in the note.
"""
from itertools import combinations,product
from random import Random
from functools import reduce
from operator import xor
import gzip,io,json
import hex_check as check
from hex_check import require
from parity import paired,circuits

def coordinates():
    def canon(x):
        h=next(v for v in x if v)
        return tuple(v*h%3 for v in x)
    def quad(x):return (sum(a*b for a,b in zip(x,x[4:]))-x[3]**2)%3
    points=[x for x in product(range(3),repeat=7) if any(x) and x==canon(x) and quad(x)==0]
    idx={v:i for i,v in enumerate(points)}
    require(len(idx)==364)
    lines=set()
    for a,b in combinations(points,2):
        def p(i,j):return a[i]*b[j]-a[j]*b[i]
        if any((p(i,j)-p(3,t))%3 for i,j,t in [(1,2,4),(5,4,2),(2,0,5),(6,5,0),(0,1,6),(4,6,1)]):continue
        c=canon(tuple((x+y)%3 for x,y in zip(a,b)))
        d=canon(tuple((x-y)%3 for x,y in zip(a,b)))
        if c in idx and d in idx:lines.add(tuple(sorted([idx[a],idx[b],idx[c],idx[d]])))
    require(len(lines)==364)
    E=sorted((v,i) for i,row in enumerate(sorted(lines),364) for v in row)
    check.DATA.write_text(json.dumps(E,separators=(',',':'))+'\n',encoding='ascii')

def euler(E,P,rng):
    L=[r[:] for r in P]
    for z in L:rng.shuffle(z)
    walk=[];st=[(0,-1)];seen=set()
    while st:
        v=st[-1][0]
        if not L[v]:
            walk.append(st.pop());continue
        i=L[v].pop()
        if i in seen:continue
        seen.add(i)
        a,b=E[i];st.append((v^a^b,i))
    walk=walk[:-1];require(len(walk)==len(E))
    Q=[None]*len(P)
    for (v,e),(_,j) in zip(walk,walk[-1:]+walk[:-1]):
        if P[v][0] in (e,j):
            Q[v]=P[v].index(e^j^P[v][0])-1
    require(set(Q)<={0,1,2})
    return Q

def forms(C,D,value,P):
    # Affine bit zero is the constant. Each higher bit names a free variable.
    n=len(P);Y=[0]*n;Y[0]=value
    t=1
    for v in range(1,n):
        if v in D:Y[v]=1
        else:Y[v]=1<<t;t+=1
    require(len(C)<=2)
    if len(C)==2:
        z=reduce(xor,(Y[v] for v,e in C[0]))
        if z<2:return
        a=z&-2;a&=-a
        v=Y.index(a);Y[v]^=z
    A=[None]*(2*n)
    for row in C:
        phase=h=1<<t;t+=1
        for v,e in row:h^=Y[v];A[e]=h
        require(h==phase)
    secure=set()
    for v,p in enumerate(P):
        d=[A[p[0]]^A[e] for e in p[1:]]
        k=sum(r<2 for r in d)
        if k!=int(v in D or v==0):return
        secure.update(r&-2 for r in d if r>=2)
    return A,secure,t

def project(data,rng):
    A,S,t=data
    rem=sorted(S);directions=[]
    while rem:
        def attempt():
            z=rng.getrandbits(t)&-2
            return [m for m in rem if (z&m).bit_count()%2==0],z
        out,z=min((attempt() for i in range(64)),key=lambda a:len(a[0]))
        require(len(out)<len(rem))
        rem=out;directions.append(z)
    # A global complementation supplies one independent phase.
    dif=[sum(1<<i for i,a in enumerate(A) if (a&z).bit_count()%2) for z in directions]
    dif.append((1<<len(A))-1)
    row=[sum(1<<i for i,a in enumerate(A) if a&1)]
    for z in dif:row += [a^z for a in row]
    return row

def group(Q,E,P,label,val,rng):
    c=circuits(len(P),E,paired(len(P),E,[label]+Q[1:]))
    perm=list(range(1,len(P)))
    for j in range(200):
        rng.shuffle(perm)
        choices=[forms(c,set(perm[i::3]),val,P) for i in range(3)]
        if all(choices):
            return [project(z,rng) for z in choices]
    raise ValueError('mark partition')

def connect(F,E,idx,load,n):
    parent=[-1]*n
    def find(v):
        while parent[v]>=0:
            u=parent[v]
            if parent[u]>=0:parent[v]=parent[u]
            v=u
        return v
    def link(i):
        a,b=E[i];u,v=find(a),find(b)
        if u==v:return False
        if parent[u]>parent[v]:u,v=v,u
        parent[u]+=parent[v];parent[v]=u
        return True
    x=F
    while x:
        d=x&-x;x-=d
        k=d.bit_length()-1
        if E[k][0]!=0:link(k)
    J=0
    for k in sorted(idx,key=load.__getitem__):
        if link(k):
            J|=1<<k;load[k]+=1
            if -parent[find(E[k][0])]==n-1:break
    require(-parent[find(1)]==n-1)
    return J

def main():
    coordinates()
    n,E,P=check.graph()
    rng=Random(140319)
    q=euler(E,P,rng)
    require(len(circuits(n,E,paired(n,E,q)))==1)
    A={(j,k):group(q,E,P,j,k,rng) for j in range(3) for k in (0,1)}
    with check.CERT.open('wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as gz,io.TextIOWrapper(gz,encoding='ascii',newline='\n') as f:
        print(''.join(map(str,q)),file=f)
        for bias in [-1,0,1,2]:
            groups=[Y for j in range(3) for Y in A[j,int(j!=bias)]]
            m=max(map(len,groups))
            rows=[x for z in groups for x in (z*(m//len(z)))]
            rng.shuffle(rows)
            cost=[0]*len(E)
            idx=[k for k,e in enumerate(E) if e[0]!=0]
            rng.shuffle(idx)
            print('law',bias,len(rows),file=f)
            for F in rows:
                J=connect(F,E,idx,cost,n)
                print(format(F,'x'),format(J,'x'),file=f)
            print('generated',bias,'bits',[len(Y).bit_length()-1 for Y in groups],'peak',max(cost),'allowed',len(rows)//12,flush=True)
            require(max(cost)*12<=len(rows))
    check.main()
if __name__=='__main__':main()
