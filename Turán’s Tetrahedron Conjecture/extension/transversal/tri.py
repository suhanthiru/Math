"""Three prescribed classes with all transversal triples available.
Inside a class the bit 1 of a pair indicates the next class in sampled
cyclic order, bit 0 indicates the preceding one. Store only the non-
transversal triples. A uniform permutation of the classes is implicit.
"""
from hosts import *
@cache
def comps(n):
    return tuple((a,b,n-a-b) for a in range(n+1) for b in range(n+1-a))
@cache
def shapes(n):
    return tuple(v for v in comps(n) if v[0]>=v[1]>=v[2])
@cache
def colors(v):return tuple(j for j,u in enumerate(v) for _ in range(u))
@cache
def groups(v):return tuple(tuple(k for k,j in enumerate(colors(v)) if j==i) for i in range(3))
@cache
def bits(v):return sum(P(i,j) for i,j in combinations(range(sum(v)),2) if colors(v)[i]==colors(v)[j])
@cache
def lifts(v,t,pi=(0,1,2)):
    return tuple(p+q+r for p,q,r in product(*(permutations(groups(v)[pi[k]],t[k]) for k in range(3))))
def flip(pi):return (pi[1]-pi[0])%3==2
@cache
def canonical(v,g):
    return min(restrict(sum(v),g,p) for p in lifts(v,v))
@cache
def graphstream(v):
    n=sum(v)
    c=colors(v)
    pairs=bits(v)
    eq=[]
    for t in subsets(n,3):
        z=tuple(c[i] for i in t)
        if len(set(z))==1:eq.append((T(n,*t),0,0))
        if len(set(z))==2:
            a=sorted(z)[1]
            j=next(i for i in z if i!=a)
            mask=P(*(i for i in t if c[i]==a))
            eq.append((T(n,*t),mask,mask if (j-a)%3==1 else 0))
    banned=[sum(T(n,*s) for s in combinations(u,3)) for u in subsets(n,4) if len({c[j] for j in u})<=2]
    out=[]
    red=pairs
    while True:
        if canonical(v,red)==red:
            G=[p for p in lifts(v,v) if restrict(n,red,p)==red]
            allow=sum(e for e,m,d in eq if red&m==d)
            forb=[x for x in banned if x&allow==x]
            rest=set()
            h=allow
            while True:
                if not any(h&x==x for x in forb):rest.add(h|red)
                if not h:break
                h=(h-1)&allow
            while rest:
                g=next(iter(rest))
                orb={restrict(n,g,p) for p in G}
                out.append(min(orb));rest.difference_update(orb)
        if not red:break
        red=(red-1)&pairs
    return tuple(sorted(out))
def plus(*z):return tuple(map(sum,zip(*z)))
@cache
def slotseq(v,*parts):
    ix=[0,0,0]
    ans=[]
    for part in parts:
        p=[]
        for j,k in enumerate(part):
            p.extend(groups(v)[j][ix[j]:ix[j]+k])
            ix[j]+=k
        ans.append(tuple(p))
    assert tuple(ix)==v
    return tuple(ans)
def arrange(seq):
    g=tuple(i for a in seq for i in a)
    return tuple(sorted(range(len(g)),key=lambda j:g[j]))
class Tri:
    def __init__(self,tops):
        self.tops=tops
        self.bnd={};self.gs={}
        self.n=0
        self.high=max(map(sum,tops))
        for u in tops:
            G=self.gs[u]=graphstream(u)
            self.bnd[u]=(self.n,self.n+len(G))
            self.n+=len(G)
            log('list',u,len(G))
    @cache
    def views(self,t):
        return tuple((v,p) for v in self.tops for p in permutations(range(3)) if all(t[j]<=v[p[j]] for j in range(3)))
    def columns(self,t,view=None):
        v,p=view or self.views(t)[0]
        perm=lifts(v,t,p);f=bits(t) if flip(p) else 0
        n=sum(v)
        for j,g in enumerate(self.gs[v],self.bnd[v][0]):
            yield j,[restrict(n,g,x)^f for x in perm]
    @cache
    def marginal(self,t,vp):
        cat=defaultdict(dict)
        for j,U in self.columns(t,vp):
            for g,x in Counter(canonical(t,w) for w in U).items():
                cat[g][j]=Fraction(x,len(U))
        return cat
    def conditions(self):
        v=self.tops[0]
        yield {i:1 for i in range(*self.bnd[v])},1,('norm',)
        for n in range(self.high,0,-1):
            for t in shapes(n):
                views=self.views(t)
                if len(views)<2:continue
                row=self.marginal(t,views[0])
                for vp in views[1:]:
                    tab=self.marginal(t,vp)
                    assert row.keys()==tab.keys()
                    for g in row:
                        z=Counter(row[g]);z.subtract(tab[g])
                        if any(z.values()):yield dict(z),0,(t,views[0],vp,g)
    def average(self,t,fun):
        return {j:Fraction(sum(fun(u) for u in U),len(U)) for j,U in self.columns(t)}
    def objective(self):
        z=Counter(self.average((3,0,0),lambda g:int(bool(g&8))))
        z.update(self.average((2,1,0),lambda g:6*int(bool(g&8))))
        return z
    def groups(self,k,s):
        for r in shapes(k):
            X=[u for u in comps(s) if self.views(plus(r,u,u))]
            if not X:continue
            if all(self.views(plus(r,a,b)) for a,b in product(X,repeat=2)):
                yield r,X
            else:
                from itertools import combinations
                best=[]
                for size in reversed(range(1,len(X)+1)):
                    for part in combinations(X,size):
                        if any(set(part)<=q for q in best):continue
                        if all(self.views(plus(r,a,b)) for a,b in combinations(part,2)):
                            best.append(set(part))
                            yield r,list(part)
    def flags(self,orders):
        for k,s in orders:
            for r,X in self.groups(k,s):
                D=defaultdict(lambda:defaultdict(Counter))
                for i,u in enumerate(X):
                    for v in X[i:]:
                        t=plus(r,u,v);n=sum(t)
                        root,a,b=slotseq(t,r,u,v)
                        for j,U in self.columns(t):
                            stats=Counter((restrict(n,g,root),restrict(n,g,root+a),restrict(n,g,root+b)) for g in U)
                            for (g,x,y),num in stats.items():
                                D[g][((u,x),(v,y))][j]+=Fraction(num,len(U))
                for g,W in D.items():
                    keys=sorted({e for k0 in W for e in k0})
                    if len(keys)<2:continue
                    for (x,y) in W:
                        if x[0]==y[0]:assert W[x,y]==W[y,x]
                    yield (r,s,g),keys,W
def tops(tag):
    t=[(4,1,0),(3,2,0),(3,1,1),(2,2,1)]
    if '5' in tag:t.insert(0,(5,0,0))
    if '6' in tag:
        t=[(4,1,1),(3,2,1),(2,2,2)]
        if '5' in tag:t.insert(0,(5,0,0))
        if 'x' in tag:t.insert(0,(4,2,0))
        if 'y' in tag:t.insert(0,(3,3,0))
    return t
