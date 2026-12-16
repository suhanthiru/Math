"""Exact reference routines for (multi)graphs, including ports and loops.

Only Python's standard library is needed. Vertices are numbered 0,...,n-1.
An edge is its index in the supplied sequence. Never simplify parallel edges.
A hole is an edge fixed to zero, and every other edge must be nonzero.
A port (v,c) contributes c at v, without another endpoint.
"""
from itertools import product

def graph6(s):
    if isinstance(s,bytes):s=s.decode('ascii')
    s=s.strip().removeprefix('>>graph6<<')
    if not s or not all(63<=ord(x)<=126 for x in s):raise ValueError('invalid graph6')
    n=ord(s[0])-63
    if n>62: raise ValueError('only the short graph6 header is supported')
    bits=''.join(format(ord(x)-63,'06b') for x in s[1:])
    m=n*(n-1)//2
    if len(bits)!=6*((m+5)//6) or '1' in bits[m:]:raise ValueError('invalid length/padding')
    return n,[(u,v) for v in range(n) for u in range(v) if bits[v*(v-1)//2+u]=='1']

def valid(n,edges,x,hole=None,ports=()):
    if x is None or len(x)!=len(edges):return False
    if hole is not None and not 0<=hole<len(edges):return False
    debt=[0]*n
    for u,c in ports:
        if not (0<=u<n and 0<=c<=3):return False
        debt[u]^=c
    for i,((u,v),c) in enumerate(zip(edges,x)):
        if not (0<=u<n and 0<=v<n and 0<=c<=3 and (c==0)==(hole==i)):return False
        debt[u]^=c;debt[v]^=c
    return not any(debt)

def flow(n,edges,hole=None,ports=()):
    """Return a tuple of Klein values or None. Works at arbitrary degrees."""
    ports=tuple(ports)
    if hole is not None and not 0<=hole<len(edges):raise ValueError('hole')
    inc=[0]*n
    debt=[0]*n
    x=[1]*len(edges)
    left=0
    for u,c in ports:
        if not (0<=u<n and 0<=c<=3):raise ValueError('port')
        debt[u]^=c
    for i,(u,v) in enumerate(edges):
        if not 0<=u<n or not 0<=v<n: raise ValueError('end')
        if i==hole:
            x[i]=0;continue
        if u==v:continue  # loops cancel in a group of exponent two
        inc[u]|=1<<i;inc[v]|=1<<i;left|=1<<i
    def visit(todo):
        low=1+len(edges)
        candidates=0
        for u,I in enumerate(inc):
            J=I&todo
            d=J.bit_count()
            if not d:
                if debt[u]:return False
                continue
            if d<low:
                low=d;candidates=J;target=debt[u]
        if not candidates:return True
        i=(candidates&-candidates).bit_length()-1
        u,v=edges[i]
        for c in ([target] if low==1 else (1,2,3)):
            if c==0:continue
            x[i]=c;debt[u]^=c;debt[v]^=c
            if visit(todo^(1<<i)):return True
            debt[u]^=c;debt[v]^=c
        return False
    if not visit(left):return None
    if not valid(n,edges,x,hole,ports):raise RuntimeError('invalid internal witness')
    return tuple(x)

def smooth(n,edges,hole):
    """Suppress two-valent vertices, discarding pure cycle components.

    The resulting list may contain parallel edges or a loop. Isolated
    vertex names are left as unused indices. A loop at a surviving
    trivalent vertex rules out a proper coloring.
    """
    if not 0<=hole<len(edges):raise ValueError('hole')
    out=[e for i,e in enumerate(edges) if i!=hole]
    for x in range(n):
        ids=[i for i,(u,v) in enumerate(out) for z in (u,v) if z==x]
        if len(ids)!=2:continue
        i,j=ids
        if i==j:
            out.pop(i);continue
        endpoints=[]
        for k in (j,i):
            u,v=out.pop(k);endpoints.append(u if x==v else v)
        out.append(tuple(endpoints))
    return out

def direct(n,edges):
    """Ordinary three-edge-coloring by recursive conflict constraints."""
    used=[set() for _ in range(n)]
    if any(u==v for u,v in edges):return None
    x=[None]*len(edges)
    def visit(todo):
        if not todo:return True
        def forbidden(i):
            u,v=edges[i]
            return used[u]|used[v]
        i=max(todo,key=lambda j:len(forbidden(j)))
        u,v=edges[i]
        for c in ('r','g','b'):
            if c in used[u] or c in used[v]:continue
            used[u].add(c);used[v].add(c);x[i]=c
            if visit(todo-{i}):return True
            used[u].remove(c);used[v].remove(c)
        return False
    if visit(set(range(len(edges)))):return ''.join(x)
    return None

def analyze(n,edges,cross=True):
    deg=[0]*n
    for u,v in edges:
        if not 0<=u<n or not 0<=v<n:raise ValueError('end')
        deg[u]+=1;deg[v]+=1
    if any(d!=3 for d in deg) or not n:raise ValueError('must be nonempty cubic')
    sol={}
    for j in [None,*range(len(edges))]:
        t=flow(n,edges,j)
        if cross:
            # Deleting a loop leaves degree one at its vertex.
            if j is not None and edges[j][0]==edges[j][1]:ok=None
            else:ok=direct(n,edges if j is None else smooth(n,edges,j))
            if (t is None)!=(ok is None):raise RuntimeError(('disagree',n,edges,j))
        sol[j]=t
    return sol

def boundary(n,edges,S,cut,hole=None):
    """Tabulate the ordered states on one shore. On a deleted port use 0."""
    S=sorted(S);label={v:i for i,v in enumerate(S)}
    inner=[i for i,(u,v) in enumerate(edges) if u in label and v in label]
    e=[(label[edges[i][0]],label[edges[i][1]]) for i in inner]
    ports=[]
    for i in cut:
        u,v=edges[i]
        if (u in label)==(v in label):raise ValueError('port is not on this cut')
        ports.append(label[u] if u in label else label[v])
    hj=inner.index(hole) if hole in inner else None
    result={}
    for word in product(*[(0,) if i==hole else (1,2,3) for i in cut]):
        y=flow(len(S),e,hj,list(zip(ports,word)))
        if y is not None:result[''.join(map(str,word))]=''.join(map(str,y))
    return inner,result

def cap(n,edges,S,cut):
    """Close a shore with an edge (2 ports) or a new vertex (3 ports)."""
    S=sorted(S);labels={x:j for j,x in enumerate(S)}
    inner=[i for i,(u,v) in enumerate(edges) if u in labels and v in labels]
    E=[(labels[edges[i][0]],labels[edges[i][1]]) for i in inner]
    pins=[labels[next(z for z in edges[i] if z in labels)] for i in cut]
    if len(cut)==2:return len(S), E+[tuple(pins)], inner+[None]
    if len(cut)==3:return len(S)+1, E+[(u,len(S)) for u in pins],inner+list(cut)
    raise ValueError('cap size')

if __name__=='__main__':
    import argparse,json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('g6',help='graph6 string or JSON [n,[[u,v],...]] with positional edges')
    a=p.parse_args().g6
    # A graph6 record of order 28 also starts with '['. Commas only
    # occur in the JSON format because graph6 codes start at ASCII 63.
    n,E=json.loads(a) if a.lstrip().startswith('[') and ',' in a else graph6(a)
    print(json.dumps({'n':n,'edges':E,'flow':{'base' if j is None else str(j):s
        for j,s in analyze(n,E).items()}},indent=1))
