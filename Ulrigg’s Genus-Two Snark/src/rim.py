"""Local certificates for a smallest square with no interior degree below six.

Labels are elements of the Klein four-group. In an abstract disk, boundary
partial sums determine the vertex labels up to translation. The audit in
rim_audit.rs uses dual incidence constraints and no vertex potentials.
"""
from collar import (K, C, coords, arc, renamed, words, labelled, obstruction,
                    OUT, check, pretty)
from itertools import product, accumulate
from hashlib import sha256
from run import build,exe
import argparse, gzip, json, subprocess

# Moves use the original vertex numbers. E removes the middle vertex
# by an ear; D folds the endpoints onto each other.
folds={
    '1122':'D234',
    '1212':'E123 E450',
    '1123':'E456 D460',
    '1213':'E123 E456 E460',
    '1222':'E123 D560',
    '1124':'E456 E467 D470',
    '1214':'E012 E023 D034',
}
families={
    'fold':list(folds),
    'even':'1216 1234 1252 1414'.split(),
    'spoke':'1223 1224 1225 1233 1243'.split(),
    'one':'1323 1324 1333'.split(),
    'opposite':'1313 1314 1315'.split(),
    'adjacent':'1133 1134 1135 1144'.split(),
    'cone4':'1232 1242'.split(),
    'cone6':'1125 1126 1215'.split(),
}

def cases():
    def least(w):
        return min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(4))
    all_types={least(''.join(map(str,t))) for t in product(range(1,8),repeat=4)
               if sum(t)<=10 and t.count(1) in (1,2)}
    check(sorted(all_types)==sorted(sum(families.values(),[])) and len(all_types)==31)
    return sorted(all_types)

def fold(n,rule,S):
    v=list(range(n))
    edges={frozenset((i,(i+1)%n)) for i in range(n)}
    for i,move in enumerate(rule.split()):
        a,b,c=map(int,move[1:])
        j=v.index(a)
        v=v[j:]+v[:j]
        check(v[:3]==[a,b,c] and frozenset((a,c)) not in edges)
        t=[w[j:]+w[:j] for w in S]
        if move[0]=='E':
            edges.add(frozenset((a,c)))
            del v[1]
            S={renamed((x^y,*r)) for x,y,*r in t if x!=y}
        else:
            check(move[0]=='D' and i+1==len(rule.split()))
            def nbr(x):
                return {u for e in edges if x in e for u in e if u!=x}
            check(nbr(a)&nbr(c)=={b})
            v=v[2:]
            S={renamed(r) for x,y,*r in t if x==y}
    check(len(v)==4 and all(w[0]==w[2] for w in S))
    return sorted(map(pretty,S))

def choices(outer,t):
    row=[];j=0
    for k in t:
        row.append(set(K)-{outer[i%len(outer)] for i in range(j,j+k+1)})
        j+=k
    check(j==len(outer))
    return product(*row)

def square(w,t):
    return not any(a!=b and b!=c and c!=d and d!=a and a^b^c^d
                   for a,b,c,d in choices(coords(w),t))

def spoke(v,j):
    for a in K:
        if a in v[:j]+v[j+1:4]:continue
        for b in K:
            if b in [a,v[0],*v[3:]]:continue
            if a^v[j]^(v[j-1] if j else b)^v[j+1]:return True
    return False

def pentagon(v):
    l,d,c,p,x,y=v
    for u in K:
        if u in (p,x,y,l):continue
        for a in K:
            if a in (d,l,u):continue
            for b in K:
                if b not in (a,u,p,c) and a^b^c^d:return True
    return False

def fork(v):
    for b,u,x,d in choices(v,[2]*4):
        if b==u or u==x or x==d:continue
        for a in K:
            if a not in (b,u,x,d) and a^b^v[0]^d:return True
    return False

def consecutive(v):
    q,w,d,l,Q,W,D,L=v
    for h in K:
        if h in (Q,W,D,L):continue
        for u in K:
            if u in (l,Q,h):continue
            for z in K:
                if z in (q,L,h,u):continue
                for a in K:
                    if a in (d,l,u):continue
                    for b in K:
                        if b in (a,u,z):continue
                        for c in K:
                            if c not in (b,z,q,w,d) and a^b^c^d:return True
    return False

def separated(v):
    u,R,D,L,z,r,d,l=v
    for p in K:
        if p in (u,R,D,L,z):continue
        for b in K:
            if b in (u,p,z):continue
            for a in K:
                if a in (u,l,d,b):continue
                for c in K:
                    if c not in (b,z,r,d) and a^b^c^d:return True
    return False

def twin(w,fn):
    n=len(w)//2
    v=coords(w)
    return not fn(v) and not fn(v[n:]+v[:n])

def strips(w,j,k):
    for a in arc(w,[2]*k):
        yield renamed(a[-j:]+a[:-j])

def double_strip(w):
    # Start at r_7. First compress the path r_7 -- r_2. The new
    # word starts on old edge 0, so the r_3 -- r_6 strip starts at 3.
    for t in arc(w,[2,2]):
        for v in arc(t[3:]+t[:3],[2,2]):
            yield renamed(v[4:]+v[:4])

def run(write=False,audit=False):
    report={'patterns':cases(),'moves':folds,'terminal':{},'data':{}}
    rows=[]
    def solve(name,n,pred,torus=False):
        W=words(n)
        S={w for w in W if pred(w)}
        levels=[len(S)]
        rank={w:'-' for w in W if w not in S}
        while S:
            live=labelled(S)
            removed={w:str(3*(len(levels)-1)+d) for w in S
                     if (d:=obstruction(w,live,torus))}
            if not removed:break
            S.difference_update(removed)
            rank.update(removed)
            levels.append(len(S))
        for w in S:rank[w]='+'
        line=' '.join([name,str(n)]+[rank[w] for w in W])+'\n'
        rows.append(line)
        report['data'][name]=dict(n=n,torus=torus,words=len(W),levels=levels,
                                  sha256=sha256(line.encode()).hexdigest())
        print(name,n,levels,flush=True)
        return S

    for key,rule in folds.items():
        t=tuple(map(int,key));n=sum(t)
        S=solve(key,n,lambda w:square(w,t))
        report['terminal'][key]=fold(n,rule,S)

    for j in (0,1):
        check(not solve('spoke'+str(j),6,lambda w:twin(w,lambda v:spoke(v,j))))
    P=solve('pentagon',6,lambda w:twin(w,pentagon))
    check(len(P)==5 and all(w[:3]==w[3:] for w in P))
    check(not solve('consecutive',8,lambda w:twin(w,consecutive)))
    V=solve('separated',8,lambda w:twin(w,separated))
    check(not solve('atU',8,lambda w:all(x in V for x in strips(w,0,1))))
    A=solve('1313',8,lambda w:square(w,(1,3,1,3)))
    check(not solve('both',10,lambda w:all(x in A for x in double_strip(w)),True))
    for j in [0,1]:
        check(not solve('row5-'+str(j),12,lambda w:all(x in A for x in strips(w,j,5)),True))
    B=solve('fork',8,lambda w:twin(w,fork))
    for k in [3,5]:
        for j in [0,2]:
            check(not solve(f'fork{k}-{j}',7+k,lambda w:all(x in B for x in strips(w,j,k)),True))
    raw=''.join(rows).encode()
    doc=OUT/'rim.json'
    path=OUT/'rim.gz'
    if write:
        OUT.mkdir(exist_ok=True)
        doc.write_text(json.dumps(report,indent=1)+'\n')
        path.write_bytes(gzip.compress(raw,mtime=0))
    else:
        check(report==json.loads(doc.read_text()))
        check(raw==gzip.decompress(path.read_bytes()))
    print(len(rows),'cases',len(raw),'bytes',sha256(raw).hexdigest(),flush=True)
    if audit:
        build(['rim_audit'])
        subprocess.run([exe('rim_audit')],input=raw,check=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--audit',action='store_true')
    run(**vars(p.parse_args()))
