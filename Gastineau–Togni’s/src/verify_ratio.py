"""Independent check of the local finite parts of the resistance proof.

No modules from this project are imported. F types are listed directly
from the degree argument. For t=8, d=2 use a bipartite matrix, independent
of the degree-sequence recursion used to produce the data. Verify the
seven printed extension rows and all their reductions by symmetry.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re


# Each triple describes path lengths in a theta graph (T) or a
# dumbbell (D). A colon gives the lengths of additional cycles.
TYPES = {
 (4,2): 'C:4',
 (6,2): 'T133 T223',
 (6,3): 'C:6',
 (8,3): 'T135 T144 T225 T234 T333 D414',
 (8,4): 'C:8 C:4,4',
 (10,4): 'T137 T146 T155 T227 T236 T245 T335 T344 D434 D425 D416 D515 T133:4 T223:4 T222:5',
 (10,5): 'C:10 C:4,6 C:5,5',
 (12,6): 'C:12 C:4,8 C:5,7 C:6,6 C:4,4,4'
}


def graph(shape,n):
    core,_,cycles=shape.partition(':')
    unused = list(range(2 if core!='C' else 0,n))
    es=set()
    def add(vs):
        es.update((min(x,y),max(x,y)) for x,y in zip(vs,vs[1:]))
    for i,k in enumerate(core[1:]):
        a,b=((0,0),(0,1),(1,1))[i] if core.startswith('D') else (0,1)
        add([a]+[unused.pop(0) for _ in range(int(k)-1)]+[b])
    if cycles:
        for k in map(int,cycles.split(',')):
            ring=[unused.pop(0) for _ in range(k)]
            add(ring+[ring[0]])
    assert not unused
    return es


def has_triangle(es):
    return any((x,z) in es and (y,z) in es for x,y in es for z in range(y+1,13))


def eight():
    """Split [8] into the four prescribed neighbors and their complement."""
    U=range(4)
    W=range(4,8)
    internal=list(combinations(W,2))+list(product([0,1],[2,3]))
    for flags in range(1<<len(internal)):
        es={e for i,e in enumerate(internal) if (flags>>i)&1}
        sizes=[(2 if i<4 else 3)-sum(i in e for e in es) for i in range(8)]
        if sum(sizes[:4])!=sum(sizes[4:]) or has_triangle(es):
            continue
        for matrix in product(*(combinations(W,k) for k in sizes[:4])):
            if any(sum(w in row for row in matrix)!=sizes[w] for w in W):
                continue
            f=es|{(u,w) for u in U for w in matrix[u]}
            if not has_triangle(f):
                yield f,[(0,1),(2,3)]


def match(vs):
    if not vs:
        yield []
        return
    # Generate all pairings, ignoring F until all pairs have been made.
    largest=max(vs)
    for i in vs-{largest}:
        for others in match(vs-{i,largest}):
            yield sorted(others+[(i,largest)])


def cases(t,d):
    if (t,d)==(8,2):
        yield from eight()
        return
    for shape in TYPES[t,d].split():
        f=graph(shape,t)
        deg=[sum(v in e for e in f) for v in range(t)]
        assert deg.count(2)==2*d and deg.count(3)==t-2*d and not has_triangle(f)
        for pairs in match({i for i,a in enumerate(deg) if a==2}):
            if f.isdisjoint(pairs):
                yield f,pairs


def check_witness(es,n,word):
    if word.startswith('B'):
        z=bytes.fromhex(word[1:])
        assert len(set(z))==len(z)==9 and max(z)<n
        for i in range(6):
            for j in (6+i%3,(i+1)%6):
                assert tuple(sorted((z[i],z[j]))) in es
        return 1
    assert set(word)<=set('012') and len(word)==len(es)
    for c in '012':
        vertices=[v for e,x in zip(sorted(es),word,strict=True) if x==c for v in e]
        assert len(vertices)==len(set(vertices))
    return 0


def check_data():
    table={}
    for record in Path('proofs/ratio.tsv').read_bytes().splitlines():
        key,value=record.decode('ascii').split('\t')
        x=bytes.fromhex(key)
        assert len(x)%2==0
        edges=frozenset(zip(x[::2],x[1::2],strict=True))
        assert len(edges)==len(x)//2 and edges not in table
        table[edges]=value
    print('Loaded',len(table),'distinct labeled input graphs.')
    grand=Counter()
    for t,d in sorted([*TYPES,(8,2)]):
        cnt=Counter()
        n=t+d
        for f,pairs in cases(t,d):
            cnt['all']+=1
            es=frozenset(f|{(v,t+i) for i,pair in enumerate(pairs) for v in pair})
            labels=list(range(n))
            for u,v in es:
                a,b=labels[u],labels[v]
                labels=[a if x==b else x for x in labels]
            if len(set(labels))>1:
                cnt['disconnected']+=1
                continue
            assert len(es)*2==3*t+2*d
            assert all(sum(i in e for e in es)==(3 if i<t else 2) for i in range(n))
            assert all(len({x for e in es if i in e for x in e}-{i})==(3 if i<t else 2)
                       for i in range(n))
            cnt['B' if check_witness(es,n,table.pop(es)) else 'ordinary']+=1
        print((t,d),sorted(cnt.items()),flush=True)
        grand.update(cnt)
    assert not table
    print('Small-graph check complete.',sorted(grand.items()))


def extensions():
    """Check the exact manuscript rows and all matching choices."""
    contents=Path('paper/ratioind.tex').read_text(encoding='utf-8')
    lines=re.findall(r'^ (II?)&([0-9,]+)&([0-2]{12})&([0-2]{12})&([0-2]{12})',contents,re.M)
    assert len(lines)==7
    for kind,top in [('I','02 03 04 12 13 14'),('II','01 02 21 03 34 41')]:
        base=[tuple(map(int,key)) for key in (top+' 25 36 47').split()]
        plain={tuple(sorted(e)) for e in base}
        syms=[p for p in permutations(range(8))
              if {tuple(sorted((p[a],p[b]))) for a,b in base}==plain]
        expected=set()
        for chosen in combinations(sorted(plain),3):
            if len(set().union(*chosen))!=6 or sum(y>=5 for x,y in chosen)>=3:
                continue
            if not has_triangle(plain-set(chosen)):
                expected.add(frozenset(chosen))
        covered=set()
        for tag,which,*words in lines:
            if tag!=kind:
                continue
            sub={tuple(map(int,k)) for k in which.split(',')}
            assert sub<=set(base)
            es=[]
            n=8
            for e in base:
                if e in sub:
                    es.extend([(e[0],n),(n,e[1])])
                    n+=1
                else:
                    es.append(e)
            for word,want in zip(words,['001','010','011'],strict=True):
                assert len(word)==len(es)
                around=[[w for e,w in zip(es,word,strict=True) if i in e] for i in range(n)]
                assert all(len(a)==len(set(a)) for a in around)
                assert ''.join(around[i][0] for i in (5,6,7))==want
            for p in syms:
                covered.add(frozenset(tuple(sorted((p[x],p[y]))) for x,y in sub))
        assert covered==expected
        print(kind,len(syms),'symmetries,',len(covered),'subdivision patterns')
    print('Checked 21 extensions read directly from the manuscript.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    extensions()
    check_data()
