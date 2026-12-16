"""Test the minimum-factor identities by binary linear algebra in each Kempe class."""
import gzip
from collections import Counter
from itertools import combinations, product
from flows import graph6
from factors import factors

def check(ok,*info):
    if not ok: raise ValueError(info)

def components(pm):
    """Two color classes co-occur precisely when their matchings are disjoint."""
    todo=set(pm)
    while todo:
        group=[todo.pop()]
        for x in group:
            add=[y for y in todo if not x&y]
            group.extend(add)
            todo.difference_update(add)
        yield sorted(group)

def minimum(E,pm,omega,stats):
    c=min(len(pm[x][0]) for x in omega)
    mins=[x for x in omega if len(pm[x][0])==c]
    chordless=all(not pm[x][1] for x in mins)
    stats[c,'classes']+=1
    stats[c,'minima']+=len(mins)
    if chordless:stats[c,'induced']+=1
    m=len(E)
    masks=[0]*m
    trans={}
    allbits=(1<<len(mins))-1
    for i,x in enumerate(mins):
        for e in range(m):
            if x>>e&1:masks[e]|=1<<i
        for T in product(*pm[x][0]):
            T=tuple(sorted(T))
            trans[T]=trans.get(T,0)|(1<<i)
    for T,bits in trans.items():
        check(bits.bit_count()>=1<<c,c,T,bits)
    # Row for T is (t_T, m_T). Every row pair must have symplectic product zero.
    # Reduce over F2 first. Cover ALL rows, including zero transversal rows.
    basis={}
    for r in range(c+1):
        for T in combinations(range(m),r):
            a=allbits
            for e in T:a&=masks[e]
            b=trans.get(T,0)
            v=(b<<len(mins))|a
            while v:
                k=v.bit_length()
                if k not in basis:
                    basis[k]=v
                    break
                v^=basis[k]
            stats[c,'rows']+=1
            if r>=c or not chordless or c==1:continue
            for pattern in product([0,1],repeat=r):
                block=allbits
                for e,y in zip(T,pattern):
                    block&=masks[e] if y else allbits^masks[e]
                check(not block or block.bit_count()>=1<<(c+2-r),'conditioning',T,block)
                for y in masks:
                    count=(block&~y).bit_count()
                    check(not 0<count<4,'fan',T,y,count)
    for v,w in combinations(basis.values(),2):
        x=((v>>len(mins))&w)^((w>>len(mins))&v)
        check(not x.bit_count()%2,'asymmetry',v,w)
    if c==2 and not chordless and len(mins)<24:stats[c,'small_with_chord']+=1
    if chordless and c>=2:
        ternary=set()
        for u in set(sum(E,())):
            if all(masks[e] for e,ends in enumerate(E) if u in ends):ternary.add(u)
        if ternary:check(len(mins)>=3<<(c+1),'three-way')
        if c==2:
            check(len(mins)>=32,'minimum',mins)
            for z,(u,v) in enumerate(E):
                a=masks[z]
                if not a or a==allbits:continue
                for j in range(4-int(u in ternary)-int(v in ternary)):
                    for U in combinations(masks,j):
                        b=a
                        for y in U:b&=y
                        check(not b.bit_count()%2,'edge parity',z,U)
    return c

def inspect(n,E,stats):
    pm={}
    for M,C,J in factors(n,E):
        if any(len(q)%2 for q in C):continue
        part={u:i for i,q in enumerate(C) for u in q}
        groups=[[] for q in C]
        for e,(u,v) in enumerate(E):
            if e not in M:
                check(part[u]==part[v])
                groups[part[u]].append(e)
        pm[sum(1<<e for e in M)]=(groups,J)
    stats[0,'graphs']+=1
    groups=list(components(pm))
    if pm:stats[0,'colorable']+=1
    if len(groups)>1:stats[0,'multi']+=1
    for omega in groups:minimum(E,pm,omega,stats)
    if len(groups)>1:
        # Test the union as well, including when the component minima differ.
        minimum(E,pm,sorted(pm),Counter())

def diamond(k):
    E=list(combinations(range(4),2))
    for i in range(k):
        u,v=E[i]
        a,b,c,d=range(4+4*i,8+4*i)
        E[i]=(u,a)
        E.extend([(a,c),(a,d),(c,d),(b,c),(b,d),(b,v)])
    return 4+4*k,E

def report(stats):
    for c in sorted(set(k[0] for k in stats)):
        print('c',c,sorted((s,t) for (k,s),t in stats.items() if k==c),flush=True)

def main():
    stats=Counter()
    for n in range(4,17,2):
        with gzip.open(f'data/tables/cub{n:02d}.g6.tsv.gz','rt') as f:
            for line in f:
                N,E=graph6(line.split()[0])
                check(n==N)
                inspect(n,E,stats)
        print('through',n,flush=True)
    report(stats)
    stats=Counter()
    for k in range(1,7):inspect(*diamond(k),stats)
    print('K4 with 1 to 6 diamonds')
    report(stats)
    check(stats[3,'classes']>0)

if __name__=='__main__':main()
