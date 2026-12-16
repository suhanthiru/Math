"""Trim the 3-label strategy and write explicit local witnesses for Lean."""
import argparse,json,random,time
from functools import lru_cache,reduce
from itertools import permutations,product
from operator import xor
from pathlib import Path
from block_strategy import Strategy, exchange, recolor, positions, require

def pack(v,b):
    return sum(x<<(b*j) for j,x in enumerate(v))


def action(c,code):
    return pack([p[(c>>(2*j))&3] for j,p in code],2)


def switches():
    for order in permutations(range(3)):
        for flips in product(range(2),repeat=3):
            yield tuple((j,(0,2,1,3) if flip else (0,1,2,3)) for j,flip in zip(order,flips))


def group(T):
    ids={}
    reps=[]
    initial=(T.init,T.init)
    for U,V in [initial]+[(p,q) for i,p in enumerate(T.sides) for j,q in enumerate(T.sides) if T.win[i][j]=='1']:
        if (U,V) in ids:continue
        i=len(reps);reps.append((U,V))
        for code in switches():
            u,v=[tuple(sorted(action(c,code) for c in B)) for B in (U,V)]
            for pair in [(u,v),(v,u)]:
                require(T.has(*pair) and (pair not in ids or ids[pair]==i),'orbit')
                ids[pair]=i
    require(len(ids)==sum(s.count('1') for s in T.win),'coverage')
    return reps,ids


def requests():
    # Four choices 0..2 and 3=empty. When both are present, either
    # mark position 0 on K on both sides, or second position 1.
    for j in range(25):
        if j<16:yield j%4,j//4,0
        else:yield (j-16)%3,(j-16)//3,1


def rules(reps,ids,T):
    C=sorted({w for c in T.K for w in permutations(c)})
    @lru_cache(None)
    def options(U,i,j):
        L=[]
        for K in C:
            result=exchange(3,U,K,(i,) if i!=3 else (),(j,) if i!=3 else ())
            L.append(ids.get(result))
        return L
    edges=[]
    for U,V in reps:
        Z=[]
        for i,j,t in requests():
            opts={}
            for a,b,K in zip(options(U,i,0),options(V,j,t),C):
                if a is None or b is None:continue
                key=(1<<a)|(1<<b)
                if key not in opts:opts[key]=K
            require(opts,'stuck')
            Z.append(opts)
        edges.append(Z)
    return edges


def trim(edges,trials,seed):
    rng=random.Random(seed);start=time.monotonic()
    m=len(edges)
    allbits=(1<<m)-1
    unique={}
    local=[]
    for fam in edges:
        keys={frozenset(o) for o in fam}
        local.append(sorted(keys,key=len))
    def prune(mask):
        while mask&1:
            old=mask
            U=mask
            while U:
                b=U&-U;U-=b
                for z in local[b.bit_length()-1]:
                    if not any(h&mask==h for h in z):
                        mask^=b
                        break
            if mask==old:return mask
        return 0
    best=allbits
    for attempt in range(trials):
        order=list(range(1,m));rng.shuffle(order)
        if attempt>1:order.sort(key=lambda j: bool((1<<j)&best and rng.random()<.65))
        mask=allbits
        for j in order:
            if not (1<<j)&mask:continue
            new=prune(mask^(1<<j))
            if new:mask=new
        if mask.bit_count()<best.bit_count():
            best=mask
            print('COMPACT',attempt,best.bit_count(),round(time.monotonic()-start,2),flush=True)
    return best


def newpair(U,K,i,j):
    X=list(U);Y=list(K)
    if i!=3:X[i],Y[j]=Y[j],X[i]
    return tuple(X),tuple(Y)

def cert(edges,mask,reps,ids):
    keep=[i for i in range(len(reps)) if (1<<i)&mask]
    ranks={s:i for i,s in enumerate(keep)}
    @lru_cache(None)
    def witness(X,Y):
        # From an unnormalized child, choose a block order and three
        # color permutations, then a swap and two label permutations.
        t=reduce(xor,X)
        require(t==reduce(xor,Y) and all(positions(t,3)),'total')
        x,y=[tuple(recolor(c,t,3) for c in H) for H in (X,Y)]
        idx=ids[tuple(sorted(x)),tuple(sorted(y))]
        for code in switches():
            v,w=[tuple(action(c,code) for c in A) for A in (x,y)]
            for swap,(a,b) in enumerate(((v,w),(w,v))):
                if (tuple(sorted(a)),tuple(sorted(b)))!=reps[idx]:continue
                p=[tuple(sorted(range(3),key=g.__getitem__)) for g in (a,b)]
                sigma=tuple(j for j,q in code)
                maps=[]
                for j,s in code:
                    h=(t>>(2*j))&3
                    maps.append(tuple(s[h if z==3 else 3 if z==h else z] for z in range(4)))
                return [ranks[idx],swap,*p,sigma,maps]
        raise ValueError((X,Y))
    items=[]
    for i in keep:
        U,V=reps[i]
        entry=[]
        for o,(a,b,t) in zip(edges[i],requests()):
            K=next(K for h,K in o.items() if h&mask==h)
            entry.append([K,witness(*newpair(U,K,a,0)),witness(*newpair(V,K,b,t))])
        items.append([U,V,entry])
    return items


def main(o):
    T=Strategy(3)
    reps,ids=group(T)
    edges=rules(reps,ids,T)
    print('FULL',len(reps),'orbits',sum(len(p) for E in edges for p in E),'answers',flush=True)
    mask=trim(edges,o.trials,3981)
    data=cert(edges,mask,reps,ids)
    out=Path(o.out)
    out.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='ascii')
    print('COMPACT_READY',len(data),out,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--trials',type=int,default=4)
    p.add_argument('--out',default='cert/compact3.json')
    main(p.parse_args())
