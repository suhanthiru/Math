"""Test the adjacent-layer criterion on explicit permutation groups.

The input generators act on disjoint blocks. The first block of q points
carries the indicated quotient. Verify a chord by tracing actual circuits
on the original Cayley graph, without using the return formula to find it.
"""
from itertools import product
from math import gcd
from pathlib import Path
import json

from flows import valid

def need(b,*info):
    if not b:raise ValueError(info)

def mul(u,v):
    return tuple(u[i] for i in v)

def inv(u):
    r=[0]*len(u)
    for i,j in enumerate(u):r[j]=i
    return tuple(r)

def powers(u):
    one=tuple(range(len(u)))
    R=[one];v=u
    while v!=one:
        R.append(v);v=mul(v,u)
    return R

def rot(n,a=1,b=1):
    return tuple((a*i+b)%n for i in range(n))

def blocks(*S):
    r=[]
    for u in S:
        j=len(r);r.extend(i+j for i in u)
    return tuple(r)

def cycle(n,*seq):
    x=list(range(n))
    for a,b in zip(seq,seq[1:]+seq[:1]):x[a]=b
    return tuple(x)

def layer_seq(q):
    for t in product((1,2,3),repeat=max(q-5,0)):
        s=(2,3,2,*t,2,3) if q>4 else (2,3,2,3)
        if (q==4 or s[q-3]==3) and all(s[i]!=s[i-1] for i in range(q)):return s
    raise ValueError(q)

def trial(label,q,eta,f,u):
    x=blocks(rot(q),f)
    a=blocks(rot(q,eta,0),u)
    one=tuple(range(len(x)))
    need(mul(a,a)==one and a!=one)
    y=mul(mul(a,x),a)
    r=mul(x,inv(y) if eta==1 else y)
    R=powers(r);m=len(R)
    def conj(p,y):return mul(mul(p,y),inv(p))
    J=set(R)&set(powers(conj(x,r)))
    k=m//len(J)
    z=R[k%m];V=powers(z)
    need(set(V)==J and all(conj(a,t) in J for t in J))
    lam=V.index(conj(x,z));mu=V.index(conj(inv(x),z))
    g=gcd(1+k*(lam+mu),len(J))
    flip=(eta==1 and m%2==0 and conj(inv(x),R[m//2])==mul(R[m//2],a))
    if eta==-1 and len(powers(x))%2:
        need(g==gcd(1+2*k,len(J)) and all(conj(a,t)==conj(x,t)==t for t in J))

    # The graph below uses ordinary multiplication by generators,
    # never the compressed pairings.
    group=[one];idx={one:0}
    for t in group:
        for gen in (x,a):
            v=mul(t,gen)
            if v not in idx:
                idx[v]=len(group);group.append(v)
    n=len(group);seq=layer_seq(q)
    E=[];C=[]
    for i,t in enumerate(group):
        w=mul(t,x)
        l=t[0];j=w[0]
        need((j-l)%q in (1,q-1))
        E.append((i,idx[w]));C.append(seq[l if j==(l+1)%q else j])
        b=idx[mul(t,a)]
        need(group[b][0]==l)
        if i<b:E.append((i,b));C.append(6-seq[l]-seq[l-1])
    inc=[[] for _ in group]
    for i,(u,v) in enumerate(E):
        inc[u].append((v,i));inc[v].append((u,i))
    need(valid(n,E,C) and all(len(I)==3 for I in inc))
    hole=E.index((0,idx[a]))
    need(C[hole]==1)
    def trace(p,s,start=0):
        prev=-1;i=start;vertices=[start];edges=[]
        while True:
            opts=[(j,e) for j,e in inc[i] if C[e] in (p,s) and e!=prev]
            need(len(opts)==(2 if prev<0 else 1))
            i,prev=opts[0];edges.append(prev)
            if i==start:break
            vertices.append(i);need(len(vertices)<=n)
        need(len(vertices)==len(set(vertices)))
        return vertices,edges
    H,W=trace(1,2)
    need(len(W)==4*m and hole in W)
    for i in W:C[i]=3-C[i]
    need(valid(n,E,C) and C[hole]==2)
    A,P=trace(1,3)
    chord=idx[a] in A
    need(chord==(not flip and g==1),label,m,k,g,flip,chord)
    result=dict(label=label,eta=eta,q=q,x=x,a=a,n=n,order_x=len(powers(x)),m=m,k=k,
                J=len(J),lam=lam,mu=mu,gcd=g,exception=flip,chord=chord,
                switched=W,cycle=P,marked=hole,initial=''.join(map(str,C)))
    if chord:
        F=C.copy()
        F[hole]=0
        for i in P[:A.index(idx[a])]:F[i]^=2
        need(valid(n,E,F,hole))
        result['deletion']=''.join(map(str,F))
    if flip:
        candidates=[e for e in P if all(group[i][0]==q-1 for i in E[e])]
        need(len(candidates)==m//2)
        target=candidates[0]
        u,v=E[target]
        _,D=trace(1,2,u)
        need(len(D)==4*m and set(D)&set(P)=={target})
        for i in P:C[i]=4-C[i]
        need(valid(n,E,C) and C[target]==3)
        V2,T=trace(1,2,u)
        need(v in V2)
        F=C.copy()
        F[target]=0
        for i in T[:V2.index(v)]:F[i]^=3
        need(valid(n,E,F,target))
        result['second_switch']=dict(target=target,old=D,new=T,
            coloring=''.join(map(str,C)),deletion=''.join(map(str,F)))
    print(label,n,m,len(J),k,lam,mu,g,flip,chord,'second_switch' in result)
    return result

if __name__=='__main__':
    rows=[]
    for p in (3,5):
        rows.append(trial(f'cyclic-{p}',7,1,rot(p),rot(p,-1,0)))
        rows.append(trial(f'dihedral-{p}',7,-1,rot(p),rot(p,1,0)))
    rows.append(trial('opposite-order-three',7,-1,
                blocks(cycle(4,0,1,2),rot(3)),blocks(cycle(4,2,3),rot(3,1,0))))
    rows.append(trial('affine',7,1,rot(29,16,0),rot(29,-1,1)))
    rows.append(trial('coincident-turns',7,1,rot(2,1,0),rot(2)))
    rows.append(trial('half-turn',7,1,cycle(4,0,1,2),mul(cycle(4,0,1),cycle(4,2,3))))
    rows.append(trial('four-layers',4,-1,rot(5),rot(5,1,0)))
    rows.append(trial('six-layers',6,1,rot(5),rot(5,-1,0)))
    need(any(r['exception'] for r in rows) and any(r['lam']>1 for r in rows))
    Path('certificates/strip.json').write_bytes((json.dumps(rows,separators=(',',':'),sort_keys=True)+'\n').encode('ascii'))
