"""Exact law at a triangle with exchanged weight at most 1/6 per corner.

Each bundle is a dictionary {edge id: positive Fraction} of total one.
marks[e] is the set of ids exchanged between bundles e and (e+1)%3.
An empty tuple denotes an inactive bundle to fill by an independent double.
The returned measure has total mass 3. Only its parity projection is glued.
"""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from collections import Counter
from math import prod
from third_round import require

H=F(1,6)
RHO=F(6,11)
C=F(7,11)


def product_pair(measure,eligible):
    S=sorted(x for x in measure if eligible(x))
    prob=sum(measure[x] for x in S)
    if not S:return {}
    return {(a,b):measure[a]*measure[b]*(1+(a!=b))/(prob**2) for a,b in combinations_with_replacement(S,2)}


def joint(groups,marks):
    require(len(groups)==len(marks)==3 and all(sum(g.values())==1 and min(g.values())>0 for g in groups),'bundle weights')
    require(all(not set(groups[i])&set(groups[(i+1)%3]) for i in range(3)),'distinct labels')
    require(all(isinstance(z,(int,F)) for g in groups for z in g.values()),'rational values only')
    groups=[{x:F(z) for x,z in g.items()} for g in groups]
    size=lambda i,e:sum((z for x,z in groups[i].items() if x in marks[e]),F(0))
    a=[size(i,i) for i in range(3)]
    require(all(a[i]==size((i+1)%3,i) and a[i]<=H for i in range(3)),'exchange')
    D=Counter()
    for v in product(*groups):
        z=F(1)
        for e in range(3):
            l,r,k=e,(e+1)%3,(e+2)%3
            x,y=v[l] in marks[e],v[r] in marks[e]
            shape=1/(a[e] if x else 1-a[e]) if x==y else 0
            m=int(v[k] in marks[r])+int(v[k] in marks[k])
            u=3*(1-H)+a[r]+a[k]-m
            z+=(shape-1)*u/(3*(2-H))
        require(z>=0,'negative odd density')
        if z:D[tuple((x,) for x in v)]=2*z*prod(g[x] for g,x in zip(groups,v))
    require(sum(D.values())==2,'odd mass')

    residual=[Counter({p:RHO*w for p,w in product_pair(g,lambda _:True).items()}) for g in groups]
    J=[Counter() for _ in range(3)]
    for e in range(3):
        l,r=e,(e+1)%3
        for flag,mass in [(False,RHO*C*(1-a[e])**2),(True,RHO*(1-C)*a[e]**2)]:
            if not mass:continue
            A,B=[product_pair(groups[h],lambda x: (x in marks[e])==flag) for h in (l,r)]
            for (p,u),(q,w) in product(A.items(),B.items()):J[e][p,q]=mass*u*w

    avoid=[];z=[]
    for i,g in enumerate(groups):
        M=marks[i]|marks[(i-1)%3]
        avoid.append(product_pair(g,lambda x:x not in M))
        z.append(sum(v for x,v in g.items() if x not in M)**2)
    i=max(range(3),key=lambda h:z[h])
    j,k=(i+1)%3,(i+2)%3
    G=RHO*(2*C-1)*z[i]
    base=min(G,RHO*C*z[j]*z[k]/(1-a[j])**2)
    extra=list(avoid)
    extra[j]=product_pair(groups[j],lambda x:x in marks[j] and x not in marks[i])
    extra[k]=product_pair(groups[k],lambda x:x in marks[j] and x not in marks[k])
    for distributions,mass in [(avoid,base),(extra,G-base)]:
        if not mass:continue
        require(all(distributions),'empty conditional pair law')
        for triples in product(*(g.items() for g in distributions)):
            row=tuple(p for p,_ in triples)
            w=mass*prod(v for _,v in triples)
            D[row]+=w
            for e in range(3):
                J[e][row[e],row[(e+1)%3]]-=w
                residual[e][row[e]]-=w
    for e in range(3):
        l,r=e,(e+1)%3
        for (p,q),w in J[e].items():
            require(w>=0,'negative two-active residual')
            if not w:continue
            row=[(),(),()];row[l]=p;row[r]=q
            D[tuple(row)]+=w
            residual[l][p]-=w;residual[r][q]-=w
    for i in range(3):
        for p,w in residual[i].items():
            require(w>=0,'negative one-active residual')
            if not w:continue
            row=[(),(),()];row[i]=p;D[tuple(row)]+=w
    empty=3-sum(D.values())
    require(empty>=0,'negative inactive mass')
    if empty:D[((),(),())]=empty
    return D,G-base


def corner_law(A,B,M):
    """Independent two-bundle formula, as a measure on parity masks.

    In each active tensor component, cancel equal labels mod 2. Doubles
    added on completely blank groups have no effect.
    """
    a=sum((F(w) for x,w in A.items() if x in M),F(0))
    require(a==sum(w for y,w in B.items() if y in M),'unequal size')
    D=Counter()
    for x,y in product(A,B):
        mark=x in M
        same=mark==(y in M)
        w=RHO+((1-RHO)/(a if mark else 1-a) if same else 0)
        D[frozenset([x,y])]+=2*A[x]*B[y]*w
    def subtype(x,y):return int(x in M)+int(y in M)
    for S in (A,B):
        for x,y in product(S,repeat=2):
            k=subtype(x,y)
            residual=RHO*[1-C,1,C][k]
            D[frozenset([x])^frozenset([y])]+=residual*S[x]*S[y]
    for x,y,u,v in product(A,A,B,B):
        k=subtype(x,y)
        if subtype(u,v)!=k or k==1:continue
        mass=RHO*((1-C)/(a*a) if k else C/(1-a)**2)
        mask=frozenset([x])^frozenset([y])^frozenset([u])^frozenset([v])
        D[mask]+=mass*A[x]*A[y]*B[u]*B[v]
    D[frozenset()]+=1-2*RHO+RHO*(C*(1-a)**2+(1-C)*a*a)
    require(sum(D.values())==3 and min(D.values())>=0,'invalid boundary law')
    return D


def check(groups,marks):
    D,spill=joint(groups,marks)
    require(sum(D.values())==3 and min(D.values())>0,'local measure')
    occurrences=[Counter() for _ in groups]
    blanks=[0]*3;views=[Counter() for _ in groups]
    for row,w in D.items():
        par=[]
        require(len({len(b)%2 for b in row})==1,'triangle parity')
        for i,B in enumerate(row):
            m=set()
            for x in B:
                occurrences[i][x]+=w
                m.symmetric_difference_update({x})
            if not B:blanks[i]+=w
            par.append(frozenset(m))
        for e in range(3):
            views[e][par[e]^par[(e+1)%3]]+=w
    for e in range(3):
        A=groups[e];B=groups[(e+1)%3];M=marks[e]
        require(all(occurrences[e][x]+2*blanks[e]*A[x]==4*A[x] for x in A),'label load')
        require(views[e]==corner_law(A,B,M),'marginal')
        X={};Y={}
        for x in A:(Y if x in M else X)[x]=A[x]
        for y in B:(X if y in M else Y)[y]=B[y]
        require(views[e]==corner_law(X,Y,M),'exchange failed')
    return len(D),spill


def example(sizes,overlaps):
    groups=[];marks=[set() for _ in range(3)]
    for i in range(3):
        a,b=sizes[i],sizes[i-1];z=overlaps[i]*min(a,b)
        weights=[1-a-b+z,a-z,b-z,z]
        groups.append({4*i+x:v for x,v in enumerate(weights) if v})
        for x,w in enumerate(weights):
            if w and x&1:marks[i].add(4*i+x)
            if w and x&2:marks[i-1].add(4*i+x)
    return groups,marks

def tests():
    MAXN=MAXG=seen=0
    for sizes in [(H,H,H),(H,H,F(7,43)),(H,F(1,9),F(1,12)),(H,H,F(0)),(H,F(1,19),F(0)),(F(0),)*3]:
        for U in product((F(0),F(1,3),F(1)),repeat=3):
            n,g=check(*example(sizes,U))
            seen+=1;MAXG=max(MAXG,g);MAXN=max(MAXN,n)
    require(MAXG>0,'second triple measure untested')
    print('SIXTH_OK triangles',seen,'max support',MAXN,'largest second triple mass',MAXG)

if __name__=='__main__':tests()
