"""Exact consequences of the six-dimensional space at length fourteen.

Use after fourteen.py. Inputs are the same integer basis and an additional
set of small separating functions. No LP solver is used in this file.
"""
from itertools import combinations
from collections import defaultdict
from fourteen import (FILE, SCALE, TOTAL, need, masks, strings, constraint, words,
                      canon, at0, verify_basis, json, Path)

CERT=Path('certificates/parallel.json')
DENOM={3:15360,4:2048,5:512,6:256,7:128}

def pos(s):
    return tuple(i for i,a in enumerate(s) if a=='1')

def targets(H):
    for m in masks():
        k=m.count('1')
        if k<3:continue
        scale,rem=divmod(SCALE*30720,92702*DENOM[k])
        need(not rem)
        b=[-a*scale for a in TOTAL]
        for w in strings(m):
            for i,t in enumerate(H[w]):b[i]+=t
        yield m,b

def moments(H):
    # Only masks containing position 0 are needed. For each mask take
    # signs at the first and last of three cyclically successive hits.
    R={}
    for w in words():
        b,_=at0(w)
        I=tuple(i for i in range(14) if b>>i&1)
        k=len(I)
        if k<4:continue
        signs=[1 if w[i-1]==w[(i+1)%14] else -1 for i in I]
        t=H[canon(w)]
        rows=R.setdefault(I,[[0]*6 for _ in I])
        for j,row in enumerate(rows):
            a=signs[j]*signs[(j+2)%k]
            for i,x in enumerate(t):row[i]+=x*a
    four={}
    triple=defaultdict(list)
    for I,rows in sorted(R.items()):
        k=len(I)
        if k==4:
            # Even length makes the two opposite products identical.
            need(all(r==rows[0] for r in rows))
            four[I]=tuple(rows[0])
        for j,row in enumerate(rows):
            T=sorted(I[(j+a)%k] for a in range(3))
            if T[0]!=0:continue
            d=T[1],T[2]-T[1],14-T[2]
            if d[0]<=d[1]<=d[2] and d[0]<=3:
                triple[','.join(map(str,d))].append(row)
    need(len(four)==84 and len(set(four.values()))==16 and len(triple)==8)
    return four,dict(sorted(triple.items()))

def rank_five_tests(four):
    # Every set of zero forms lies in a proper subspace modulo 1009
    # after taking a primitive integral parameter vector. Extend its
    # span to dimension five using the 16 rows. Find all such spans.
    p=1009
    need(all(p%d for d in range(2,32)))
    rows=sorted(set(four.values()))
    counts=[[sum(r==v and j in I for I,r in four.items()) for j in [0,2,3,4,5,6,7]]
            for v in rows]
    need([sum(z) for z in zip(*counts)]==[84,28,21,22,22,22,22])
    best=[100]*7
    planes=set()
    for B in combinations(rows,5):
        piv={}
        for r in B:
            x=[a%p for a in r]
            for i in range(6):
                if not x[i]:continue
                if i in piv:
                    f=x[i];x=[(a-f*b)%p for a,b in zip(x,piv[i])]
                else:
                    u=pow(x[i],-1,p)
                    piv[i]=[a*u%p for a in x]
                    break
        if len(piv)<5:continue
        t,=set(range(6))-set(piv)
        h=[0]*6;h[t]=1
        for i in sorted(piv,reverse=True):
            h[i]=-sum(u*v for u,v in zip(h,piv[i]))%p
        need(all(sum(u*v for u,v in zip(h,r))%p==0 for r in B))
        out=tuple(i for i,r in enumerate(rows) if sum(u*v for u,v in zip(h,r))%p)
        need(out,'full rank')
        planes.add(out)
    for out in planes:
        val=[sum(z) for z in zip(*(counts[i] for i in out))]
        best=list(map(min,best,val))
    need(best==[44,13,8,9,8,7,6],best)
    print('Distinct rank-five spans',len(planes),'minima',best,'global',14*best[0]//4)

def verify():
    H=json.loads(FILE.read_bytes())['basis']
    verify_basis(H)
    data=json.loads(CERT.read_bytes())
    B=dict(targets(H))
    need(len(B)==41 and set(data['masks'])==set(B))
    for m,b in B.items():
        a=data['masks'][m]
        v=constraint(H,a['weights'])
        q=a['scale']
        need(type(q) is int and q>0 and all(x<=q*y for x,y in zip(v,b)),m,v,b)
    print('All 41 mask bounds verified. Denominators',DENOM)
    four,triples=moments(H)
    rank_five_tests(four)
    need(set(data['triples'])==set(triples))
    for name,D in triples.items():
        a=data['triples'][name]
        v=constraint(H,a['weights'])
        signs=a['moments']
        need(len(signs)==len(D) and all(type(s) is int for s in signs))
        for z,r in zip(signs,D):
            v=[x+z*y for x,y in zip(v,r)]
        need(all(x<0 for x in v),name,v)
    print('Forced parallel triples for gap patterns',sorted(triples))

if __name__=='__main__':verify()
