"""Four choices for a local exchange with no bound on the number of goods (Proposition 9a).

Bundles are disjoint finite bit masks. Rows v[i][mask] give exact nonnegative
additive values. The order is s, a, b, p. A call returns the branch number and
four new masks. These form a partial EFX0 assignment. The routine can be used
on its own, without the ten-good certificates or a solver.
"""

def sub(m):
    b=m
    while b:
        yield b
        b=(b-1)&m
    yield 0

def atoms(m):
    while m:
        g=m&-m
        m-=g
        yield g

def deletions(m):
    return (m-g for g in atoms(m))

def require(test,message):
    if not test:
        raise ValueError(message)

def exchange(x,v,r,rb,f,extra=0):
    """r is the retained part at a. A singleton r always suffices.
    With a larger r, the two additional safety tests below must pass.
    Extra goods may be included if each is below all old floors.
    """
    z,xa,xb,xp=x
    s,a,b,p=v
    u=tuple(row[q] for row,q in zip(v,x))
    require(all(type(k) is int and k>=0 for k in (*x,r,rb,f,extra)),'bad mask')
    require(sum(x)+f+extra==z|xa|xb|xp|f|extra,'overlap')
    require(z.bit_count()==f.bit_count()==1 and xp.bit_count()>=2,'bundle sizes')
    require(0<r<xa and r&xa==r and 0<rb<xb and rb&xb==rb,'retained parts')
    qa=xa-r
    d=qa+rb
    e=qa+xb+extra
    pa=r+f
    pb=rb+f
    for row,floor in zip(v,u):
        require(all(row[m]<=floor for q in x for m in deletions(q)),'old EFX0')
        require(all(row[g]<=floor for g in atoms(f+extra)),'spare good')
        require(max(row[xa],row[xb])<=floor,'source')
        require(all(row[m]<=floor for m in deletions(pa)),'unsafe first claim')
    require(s[pa]>s[z]>=s[pb] and a[pb]>a[xa]>=a[pa] and b[z]>b[xb],
            'cycle comparisons')
    def low(q):
        return s[q]<=s[z] and b[q]<=b[z] and p[q]<=p[xp]
    # U contains every subset of E whose proper subsets are low.
    # Nonnegativity lets us check only the one-good deletions.
    family=[q for q in sub(e) if all(low(m) for m in deletions(q))]
    def best(row,menu):
        return max(menu,key=row.__getitem__)
    B=best(a,family)
    def fits(q):
        return all(a[m]<=a[B] for m in deletions(q))
    require(fits(pa),'first claim threshold')
    t=best(p,deletions(pa))
    W=best(p,(q for q in sub(xp) if fits(q)))
    if p[W]>=p[t] and all(p[m]<=p[W] for m in deletions(B)):
        return 1,(pa,B,z,W)
    G=min((q for q in sub(xp) if a[q]>a[B]),key=int.bit_count)
    C=best(p,family)
    if p[C]>=p[t]:
        return 2,(pa,G,z,C)
    H=min((q for q in sub(d) if not low(q)),key=int.bit_count)
    if p[z]>=p[t]:
        return 3,(pa,G,H,z)
    return 4,(z,G,H,t)
