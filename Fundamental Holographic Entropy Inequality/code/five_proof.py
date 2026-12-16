"""Prepare the five-party Hilbert basis calculation. Python 3.11+, stdlib.
All coordinates, cone enumeration and orbit reductions are exact.
Run from the project root. The second stage is five_cells.cpp.
"""
from itertools import combinations,permutations
from math import gcd,lcm
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
import json,sys,time
from verify import require,unpack,read,verify
from rank import subsets,bruteforce,flowcut,basis

PARTIES=range(6)
PAIRS=list(combinations(PARTIES,2))
BASE=list(combinations(range(5),2))
SUBSETS=subsets(5)
TRI=[i for i in range(16)]
PERMS=list(permutations(PARTIES))
UNIT=[tuple(int(i==j) for j in TRI) for i in TRI]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def primitive(r):
    z=gcd(*r)
    require(z>0,'zero normal')
    return tuple(a//z for a in r)
def bits(s):
    while s:
        t=s&-s;yield t.bit_length()-1;s-=t
def mark(b):return sum(1<<i for i,t in enumerate(b) if t)
def half(x):
    require(x%2==0,'half-integer')
    return x//2

def from_graph(b,h):
    d=[half(sum(t for t,uv in zip(b,PAIRS) if i in uv)) for i in PARTIES]
    return tuple([b[PAIRS.index(e)] for e in BASE]+d[:5]+[h])
def graph(x):
    a=dict(zip(BASE,x[:10]))
    for i in range(5):a[(i,5)]=2*x[10+i]-sum(a[e] for e in BASE if i in e)
    return tuple(a[e] for e in PAIRS)
def normal(x):
    b=graph(x)
    def term(m):
        c=half(sum(t for t,(i,j) in zip(b,PAIRS) if (m>>i^m>>j)&1))
        return (c-x[-1])*(1 if m.bit_count()%2 else -1)
    return tuple(map(term,SUBSETS))
def star(q,S):
    return sum(t*min((m&S).bit_count(),(S&~m).bit_count()) for m,t in zip(SUBSETS,q))
def coords(q):
    b=[half(star(q,63^(1<<i)^(1<<j))) for i,j in PAIRS]
    h,v=divmod(sum(b)-half(star(q,63)),3)
    require(v==0,'noninteger height')
    x=from_graph(b,h)
    require(tuple(q)==normal(x),'superbalanced normal form')
    return x
def perm_indices(p):
    idx={m:i for i,m in enumerate(SUBSETS)}
    def act(m):
        s=sum(1<<p[j] for j in range(5) if m>>j&1)
        return idx[s^63 if s&32 else s]
    return tuple(map(act,SUBSETS))
def relabel(z,index):return tuple(z[j] for j in index)

def dual(rays,d,trace=False):
    """All extreme directions of {x : r.x >= 0 for r in rays}.
    Start with a simplicial cone. A crossing pair gives a new extreme
    direction iff its common tight equations cut out a two-face.
    Test using incidence with all the old rays.
    """
    rays=list(dict.fromkeys(rays))
    keep,_=basis(rays)
    require(len(keep)==d,'span')
    I=[tuple(int(i==j) for j in range(d)) for i in range(d)]
    U=[[Fraction(a) for a in rays[k]+I[i]] for i,k in enumerate(keep)]
    for j in range(d):
        i=next(i for i in range(j,d) if U[i][j])
        U[i],U[j]=U[j],U[i]
        v=U[j][j]
        U[j]=[a/v for a in U[j]]
        for i in range(d):
            if i!=j and U[i][j]:
                v=U[i][j]
                U[i]=[a-v*b for a,b in zip(U[i],U[j])]
    V=[]
    for i in range(d):
        D=lcm(*(r[i+d].denominator for r in U))
        V.append((tuple(int(r[i+d]*D) for r in U),((1<<d)-1)^(1<<i)))
    p=d
    for j,r in enumerate(rays):
        if j in keep:continue
        val=[dot(v,r) for v,_ in V]
        pos=[i for i,t in enumerate(val) if t>0]
        neg=[i for i,t in enumerate(val) if t<0]
        require(bool(pos),'dimension drops')
        W=[(v,z|(int(t==0)<<p)) for t,(v,z) in zip(val,V) if t>=0]
        if neg:
            inc=[0]*p
            for i,(v,s) in enumerate(V):
                for k in bits(s):inc[k]|=1<<i
            universe=(1<<len(V))-1
            for a in pos:
                va,sa=V[a]
                for b in neg:
                    vb,sb=V[b];s=sa&sb
                    if s.bit_count()<d-2:continue
                    other=universe^(1<<a)^(1<<b)
                    for k in bits(s):
                        other&=inc[k]
                        if not other:break
                    if other:continue
                    v=primitive([val[a]*y-val[b]*x for x,y in zip(va,vb)])
                    W.append((v,s|1<<p))
        V=W;p+=1
        if trace:print('DD',p,len(V),flush=True)
    return [v for v,s in V]

def bottom(V):
    # Work in the direct (b,h) coordinates for this small enumeration.
    P=UNIT.copy();big=P[:-1]
    for i in PARTIES:
        a=tuple(int(i in e) for e in PAIRS)+(0,)
        big.append(tuple(2*y-x for x,y in zip(a,UNIT[-1])))
        for j,e in enumerate(PAIRS):
            if i in e:big.append(tuple(x-2*y for x,y in zip(a,UNIT[j])))
    # Add one vertex's degree and dominance tests at a time.
    L=dual(P+big[15:],16,'--trace' in sys.argv)
    expected={graph(x)+(x[-1],) for x in V}|{UNIT[-1]}
    require(len(L)==len(expected) and set(L)==expected,'unexpected lower polytope')
    T=[graph(x)+(x[-1],) for x in UNIT]
    return {primitive([dot(b,t) for t in T]) for b in big}

def data():
    # Reconstruct all 357 proposed generators from the pinned five-party sample.
    data=sorted(json.loads(Path('records/five.json').read_text()),key=lambda z:z['row'])
    require([z['row'] for z in data]==list(range(8)),'five-party rows')
    indices=list(map(perm_indices,PERMS))
    qset=[];V=[]
    for j,z in enumerate(data):
        q=z['vector']
        if j==2:
            require(q[0]==q[1]==1 and q[5]==-1 and sum(map(abs,q))==3,'SA')
            continue
        state=read(f'certificates/n5_{j}_unit.json.gz' if j!=5 else 'certificates/list_5_unit.json.gz')
        verify(state,expected=(q,1,'unit',False))
        orbit=sorted({relabel(q,p) for p in indices})
        V.extend(map(coords,orbit));qset.extend(orbit)
    require(len(V)==len(set(V))==357,'generator orbits')
    require(len(basis(V)[0])==16,'rank')
    require(all(gcd(*v)==1 and gcd(*normal(v))==1 for v in V),'primitive rays')
    # Check the combinatorial description independently, using labeled edges.
    triangles=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]
    families=[([(j,(j+1)%n) for j in range(n)],1,size)
              for n,size in zip(range(3,7),(20,45,72,60))]
    families.extend((triangles+2*[(i,i+3) for i in range(k)],h,size)
                    for k,h,size in [(0,1,10),(1,2,90),(3,2,60)])
    proposed=set()
    for edges,h,size in families:
        family=set()
        for p in PERMS:
            weights=[0]*15
            for a,b in edges:weights[PAIRS.index(tuple(sorted((p[a],p[b]))))]+=1
            family.add(from_graph(weights,h))
        require(len(family)==size and not family&proposed,'graph orbits')
        proposed.update(family)
    require(proposed==set(V),'graph interpretation of generators')
    at={q:i for i,q in enumerate(qset)}
    D=[normal(x) for x in UNIT]
    # Independent graph generators of all necessary half-spaces.
    graphs=json.loads(Path('certificates/five_graphs.json').read_text())
    require(len(graphs)==19,'graph count')
    rowsets=[];H=[];reps=[]
    for j,g in enumerate(graphs):
        ent=bruteforce(g,5)
        require(ent==flowcut(g,5),'cut disagreement')
        if j==0:
            require(not any(dot(a,ent) for a in D),'Bell')
            continue
        def entropy(mask):
            return ent[SUBSETS.index(mask^63 if mask&32 else mask)]
        for a,b in PAIRS:
            require(entropy(1<<a)+entropy(1<<b)==entropy((1<<a)|(1<<b)),
                    'pair is not additive')
        orbit=sorted({relabel(ent,p) for p in indices})
        u=[primitive([dot(a,s) for a in D]) for s in orbit]
        require(len(set(u))==len(u),'unexpected stabilizer')
        H.extend(u);reps.append((j,u[0]))
        if j not in (1,2,9):
            stab=[p for p in indices if relabel(orbit[0],p)==orbit[0]]
            rowsets.append((j,u[0],stab))
    require(len(H)==len(set(H))==2252,'half-space orbits')
    H.sort()
    large=bottom(V)
    require(len(large)==51 and large<=set(H) and
            all((r in large)==(j in (1,2,9)) for j,r in reps),'lower rows')
    require(all(r[-1]<0 for r in H if r not in large),'upper bound direction')
    print('Lower polytope verified, 358 rays including the vertical ray.',flush=True)
    M=[tuple(dot(a,v) for v in V) for a in H]
    require(all(min(m)==0 for m in M),'invalid ray')
    # On the 51 degree, dominance and nonnegativity rows every height-one
    # generator has cost 0 or 1. A pair of distinct height-two generators
    # always permits a height-one choice at all common tight lower rows.
    one=[i for i,v in enumerate(V) if v[-1]==1]
    two=[i for i,v in enumerate(V) if v[-1]==2]
    big=[m for m,r in zip(M,H) if r in large]
    require((len(one),len(two))==(207,150) and all(max(m[i] for i in one)==1 for m in big),'levels')
    zeros=[mark(t==0 for t in m) for m in big]
    seed=mark(v[-1]==1 for v in V)
    for u,w in combinations(two,2):
        choices=seed
        for z in zeros:
            if z>>u&1 and z>>w&1:choices&=z
        require(choices!=0,'pair has no height-one replacement')
    # Orbit representatives of possible apices above each upper facet.
    tasks=[]
    for j,r,stab in rowsets:
        k=H.index(r)
        y=[i for i in one if M[k][i] and
           all(at[relabel(qset[i],s)]>=i for s in stab)]
        tasks.append((j,k,y))
    return V,H,M,tasks

def upper(V,H,M,k):
    """All ridges of an upper facet by exact DD in its own 15-space."""
    Z=[i for i,v in enumerate(M[k]) if not v]
    drop=next(i for i,z in enumerate(H[k]) if z)
    T=[V[i][:drop]+V[i][drop+1:] for i in Z]
    facets=dual(T,15)
    ref={mark(m[i]==0 for i in Z) for m in M}
    for h in facets:
        val=[dot(h,x) for x in T]
        require(min(val)==0 and mark(t==0 for t in val) in ref,'missing inequality on upper face')
    return Z,len(facets)

def simplices(M,Z):
    # All facets of a face are its maximal proper intersections with
    # facets of the parent. Each cone is covered by joining one ray to
    # the children that omit it.
    U=sum(1<<i for i in Z)
    parents=[sum((m[i]==0)<<i for i in Z) for m in M]
    def pull(w,d,par,base):
        if w.bit_count()==d:
            yield base+tuple(bits(w))
            return
        out=[];score={i:0 for i in bits(w)}
        for s in sorted({w&p for p in par},key=lambda x:(-x.bit_count(),x)):
            if s==w or s.bit_count()<d-1:continue
            if any(s&~u==0 for u in out):continue
            out.append(s)
            for j in bits(s):score[j]+=1<<s.bit_count()
        require(len(out)>=d,'facet count')
        i=max(score,key=score.get)
        for u in out:
            if not (u>>i&1):yield from pull(u,d-1,out,base+(i,))
    yield from pull(U,15,parents,())

def run(file):
    start=time.monotonic()
    V,H,M,tasks=data()
    out=[]
    for j,k,y in tasks:
        Z,r=upper(V,H,M,k)
        T=list(simplices(M,Z))
        require(T and y,'empty task')
        out.append((j,k,y,T))
        print('type',j,'on face',len(Z),'ridges',r,'pieces',len(T),'apices',len(y),flush=True)
    with Path(file).open('w',encoding='ascii',newline='\n') as f:
        print(len(V),len(H),len(out),file=f)
        for v in V+H:print(*v,file=f)
        for j,k,y,T in out:
            print(j,k,len(y),len(T),file=f);print(*y,file=f)
            for b in T:print(*b,file=f)
    print('All upper faces verified. Pyramids',sum(len(y)*len(T) for j,k,y,T in out),'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':
    run('tmp/five_cells.txt')
