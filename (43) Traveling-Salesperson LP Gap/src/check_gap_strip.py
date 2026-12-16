"""Exact independent replay of three-column gap rules.

Enumerate the homogeneous equations from the ambient orthant, using
nonnegative slacks as support bits. Compare the primitive integer rays and
verify local laws by explicit edges on six physical vertices.
"""
from functools import reduce
from math import gcd
from collections import Counter
import gzip,json,time,argparse
from pathlib import Path

def need(x,*a):
    if not x:raise ValueError(a)

def ports(index):
    i=(index>>1)&1;j=index&1
    return (1-i,i,1-j,j) if index<4 else (i,i,j,j)

def rows(x,version):
    p=x[:12];w=sum(p)
    a,b,c,d,e,f,g,h=x[12:]
    # First 3 rows equality, others >= 0
    yield a+b+c+d-w
    yield e+f+g+h-w
    yield b+d-g-h
    Y=p[4:8];t=sum(Y);gap=sum(p[8:12]);single=w-t-gap
    yield w-3*t
    yield w-3*(gap+Y[3])
    yield 4*w-3*(single+2*(gap+Y[2]+Y[3]))
    yield 4*w-3*(single+2*(gap+Y[1]+Y[3]))
    sums=[a+b,c+d,e+g,f+h]
    for j in [3,2,1,0]:
        o=sum(z*ports(i)[j] for i,z in enumerate(p))
        yield 4*sums[j]-3*o
        yield 3*o+4*sums[j^1]-2*w
    # Relabel states independently so the smaller marginal has index one.
    for i,s in enumerate([b+d,c+d,f+h]):
        yield w-2*s
        if version=='fixed':yield 8*s-w
        elif i==0:yield 8*s+3*single-2*w

def enumerate_exact(version, size=20, equalities=3, matrix=rows):
    # Pairing two rays is allowed only if their support union has
    # dimension two. Since both are positive on their own support, any
    # third old ray supported inside the union excludes adjacency.
    start=time.perf_counter()
    V={tuple(int(i==j) for j in range(size)):1<<i for i in range(size)}
    d=size
    for k in range(len(list(matrix((0,)*size,version)))):
        R={};pos=[];neg=[];columns=[0]*d
        for u,(x,m) in enumerate(V.items()):
            h=list(matrix(x,version))[k]
            if not h:R[x]=m
            if h>0:
                pos.append((x,m,h))
                if k>=equalities:R[x]=m|(1<<d)
            if h<0:neg.append((x,m,-h))
            b=m
            while b:
                sign=b&-b;b^=sign
                columns[sign.bit_length()-1]|=1<<u
        allbits=(1<<d)-1
        # column masks of rays vanishing on a specified coordinate
        ids=(1<<len(V))-1
        zeros=[ids^v for v in columns]
        for x,i,a in pos:
            for y,j,b in neg:
                m=i|j
                if m.bit_count()>k+2:continue # k previous equations including slack rows
                common=allbits^m;U=ids
                while common:
                    col=common&-common;common-=col
                    U&=zeros[col.bit_length()-1]
                if U&(U-1)&((U&(U-1))-1):continue
                z=[b*t+a*v for t,v in zip(x,y)]
                g=reduce(gcd,z);r=tuple(v//g for v in z)
                need(r not in R)
                R[r]=m
        V=R
        if k>=equalities:d+=1
        print('KERNEL',k,len(V),round(time.perf_counter()-start,2),flush=True)
    return set(V)

def verify(x,terms,version):
    need(len(x)==20 and all(type(v)is int and v>=0 for v in x))
    r=list(rows(x,version))
    need(not any(r[:3]) and min(r)>=0)
    W=sum(x[:12]);need(W>0)
    visits=Counter();loads=[0]*11
    ends=[(0,3),(0,2),(1,3),(1,2),(2,5),(2,4),(3,5),(3,4),
          (0,1),(2,3),(4,5)]
    for w,s,links,rungs in terms:
        need(type(w)is int and w>0 and type(s)is int and 0<=s<12)
        need(len(rungs)==3 and all(z in [1,2] for z in rungs))
        need(all(type(e)is int and 0<=e<8 for e in links))
        m=sum(e<4 for e in links);n=len(links)-m
        need((m,n) in ([(1,1)] if s<4 else [(2,2)] if s<8 else [(2,2),(0,2),(2,0)]))
        a,b,c,d=ports(s)
        degree=[b,a,0,0,c,d]
        comp=[{i} for i in range(6)]
        for e,z in enumerate([links.count(i) for i in range(8)]+rungs):
            if z:
                u,v=ends[e];degree[u]+=z;degree[v]+=z;loads[e]+=w*z
                A=comp[u]|comp[v]
                for t in A:comp[t]=A
        need(all(d>0 and d%2==0 for d in degree))
        need(len(comp[0])==6 if s<8 else len(comp[0]|comp[5])==6)
        visits[s]+=w
    M=sum(visits.values())
    need(M>0 and all(W*visits[i]==M*x[i] for i in range(12)))
    need(all(3*W*v<=4*M*x[12+i] for i,v in enumerate(loads[:8])))
    need(all(3*v<=4*M for v in loads[8:]))
    return M

def run(version,name):
    U=enumerate_exact(version);N=len(U)
    m=mass=terms=0
    with (gzip.open(name,'rt') if name.endswith('.gz') else open(name)) as f:
        for s in f:
            x,T=json.loads(s)
            w=verify(x,T,version)
            U.remove(tuple(x))
            terms+=len(T);m=max(m,len(T));mass=max(mass,w)
    need(not U)
    print('GAP_LAWS_OK',version,'vertices',N,'terms',terms,'max length',m,'max mass',mass,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--version',choices=['fixed','adaptive'],default='adaptive')
    p.add_argument('--file',default='cert/gap_strip.jsonl.gz')
    o=p.parse_args()
    run(o.version,o.file)
