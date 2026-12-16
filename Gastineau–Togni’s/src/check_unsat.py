"""Pure Python, no solver, no graph packages. Check graph6 -> CNF -> RUP.

Deletion hints are ignored. Each added clause must follow by unit propagation
from the original formula and checked additions, up to and including empty.
Use Python without -O. No dependence on solver internals or its model parser.
"""
from itertools import combinations
from pathlib import Path

def read_graph(data):
    n=data[0]-63
    assert 0<n<=62 and len(data)==1+(n*(n-1)//2+5)//6
    assert all(63<=b<=126 for b in data)
    assert not (data[-1]-63) & ((1<<((-n*(n-1)//2)%6))-1)
    edges=sorted((u,v) for k,(u,v) in enumerate(combinations_col(n))
                 if (data[1+k//6]-63) & (32>>(k%6)))
    return n,edges

def combinations_col(n):
    for v in range(n):
        for u in range(v):
            yield u,v

def model(name):
    # Outer pentagon, pentagram and spokes. Expand 0, retaining the 0--1 edge.
    edges=set()
    for i in range(5):
        edges.add(tuple(sorted((i,(i+1)%5))))
        edges.add(tuple(sorted((i+5,(i+2)%5+5))))
        edges.add((i,i+5))
    if name=='petersen':
        return 10,sorted(edges)
    assert name=='tietze'
    edges-={(0,4),(0,5)}
    edges|={(0,10),(0,11),(10,11),(4,10),(5,11)}
    return 12,sorted(edges)

def expected(n,es):
    nb=[set() for i in range(n)]
    for u,v in es:
        nb[u].add(v)
        nb[v].add(u)
    assert all(len(x)==3 for x in nb)
    reached={0}
    for i in range(n):
        reached.update(set().union(*(nb[a] for a in reached)))
    assert len(reached)==n
    # Use disjoint closed neighborhoods of the two endpoints as test for
    # distance >=4, and direct intersection for ordinary colors.
    ends=[set(e) for e in es]
    balls=[{a,b}|nb[a]|nb[b] for a,b in es]
    all_clauses=[]
    for i in range(len(es)):
        colors=list(range(4*i+1,4*i+5))
        all_clauses.append(colors)
        for a,b in combinations(colors,2):
            all_clauses.append([-a,-b])
        for j in range(i):
            if ends[i] & ends[j]:
                all_clauses.extend([-(4*i+c),-(4*j+c)] for c in range(1,4))
            if balls[i] & balls[j]:
                all_clauses.append([-4*(i+1),-4*(j+1)])
    return all_clauses

def norm(clauses):
    return sorted(tuple(sorted(row)) for row in clauses)

def clause(words,top):
    row=list(map(int,words))
    assert row[-1]==0 and all(1<=abs(x)<=top for x in row[:-1])
    return row[:-1]

def contradiction(formula,added):
    # Repeated complete scans make the proof check transparent.
    true={-x for x in added}
    while True:
        before=len(true)
        for row in formula:
            undecided=None
            for x in row:
                if x in true:
                    break
                if -x not in true:
                    if undecided is not None:
                        break
                    undecided=x
            else:
                if undecided is None:
                    return True
                true.add(undecided)
        if len(true)==before:
            return False

def check(name):
    base=Path('proofs')/name
    n,es=read_graph(base.with_suffix('.g6').read_bytes().strip())
    assert (n,es)==model(name)
    header,*body=base.with_suffix('.cnf').read_text().splitlines()
    kind,fmt,nv,nc=header.split()
    top=4*len(es)
    assert (kind,fmt,int(nv),int(nc))==('p','cnf',top,len(body))
    formula=[clause(s.split(),top) for s in body]
    assert norm(formula)==norm(expected(n,es))
    additions=0
    for i,s in enumerate(base.with_suffix('.drat').read_text().splitlines()):
        if s.startswith('d '):
            continue
        row=clause(s.split(),top)
        assert contradiction(formula,row),(name,i,row)
        additions+=1
        if not row:
            print(name,n,len(es),'CNF exactly matched',nc,'clauses,',additions,'RUP additions through empty')
            return
        formula.append(row)
    raise ValueError('missing empty clause')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    for name in ('petersen','tietze'):
        check(name)
