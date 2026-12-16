"""Standalone arbitrary-precision closure of the cases passed over by prove.cpp."""
from boundary import *
from functools import lru_cache,cache
from operator import add
unit=[tuple(int(i==j) for j in V) for i in V]
def checkzero(Q,quiet=True):
    # Necessary for full support equality. Positive vector in kernel.
    # Gaussian elimination plus exhaustive basic nonnegative solutions.
    M=[[R(a) for a in row]+[R(0)] for row in Q]
    M.append([R(1)]*8)
    cover=set()
    for fit in range(1,8):
        for u in combinations(V,fit):
            B=[[row[j] for j in (*u,7)] for row in M]
            for i in range(fit):
                h=next((s for s in range(i,8) if B[s][i]),None)
                if h is None:break
                B[i],B[h]=B[h],B[i]
                B[i]=[v/B[i][i] for v in B[i]]
                for j in range(8):
                    if j!=i and B[j][i]:
                        B[j]=[a-B[j][i]*b for a,b in zip(B[j],B[i])]
            else:
                if any(row[-1] for row in B[fit:]):continue
                if min(row[-1] for row in B[:fit])<=0:continue
                cover.update(u)
                if not quiet:print(u,'weights',[row[-1] for row in B[:fit]])
    return ''.join(map(str,sorted(set(V)-cover)))

def repair(t,limit=50000,enhanced=False):
    counts=Counter()
    cf=[[2*t.table[a,b,i]-t.table[a,a,i]-t.table[b,b,i] for i in V] for a,b in pairs]
    D=[[[5-9*t.table[a,b,i] for i in V] for b in V] for a in V]
    @cache
    def form(v,w):
        return tuple(sum(x*y*D[i][j][k] for i,x in enumerate(v) if x for j,y in enumerate(w) if y) for k in V)
    @cache
    def masks(q):
        return sum((x>=0)<<i for i,x in enumerate(q)),sum((x>0)<<i for i,x in enumerate(q))
    @cache
    def curvature(v):
        return sum((sum(a*b for a,b in zip(v,c))>0)<<i for i,c in enumerate(cf))
    @cache
    def qm(v):return tuple(u/(sum(v)**2) for u in form(v,v))
    @cache
    def cost(v,w):
        f=2/(sum(v)*sum(w))
        return sum(abs(a+b-c*f) for a,b,c in zip(qm(v),qm(w),form(v,w)))
    @cache
    def support(v):return sum(bool(a)<<i for i,a in enumerate(v))
    def node(rays,depth):
        counts['nodes']+=1
        if counts['nodes']>limit or depth>100:return False
        counts['depth']=max(depth,counts['depth'])
        nz=127
        for a,b in mons(rays,2):
            nz&=masks(form(a,b))[0]
            if not nz:break
        if nz:
            possible=0
            for v in rays:
                if nz&masks(form(v,v))[1]==0:possible|=support(v)
            if possible!=127:
                counts['degree']+=1
                return True
        pos=0
        for v in rays:pos|=curvature(v)
        if pos!=2**21-1:
            counts['curvature']+=1
            return True
        if enhanced:
            qq=[form(a,b) for a,b in mons(rays,2)]
            live=list(rays)
            for i,j in pairs:
                posok=all(r[i]>=r[j] for r in qq)
                negok=all(r[i]<=r[j] for r in qq)
                if posok or negok:
                    live=[b for b in live if form(b,b)[i]==form(b,b)[j]]
            if nz:live=[b for b in live if nz&masks(form(b,b))[1]==0]
            if len(live)<len(rays):
                possible=0
                for b in live:possible|=support(b)
                if possible!=127:
                    counts['difference']+=1
                    return True
        for v in rays:
            if sum(v)==1:continue
            for a,b in mons(rays,2):
                val=sum(x*y for x,y in zip(v,form(a,b)))
                if val<0 or (val==0 and a==b):break
            else:
                counts['mixed']+=1;return True
        i,j=max(pairs,key=lambda ij:cost(rays[ij[0]],rays[ij[1]]))
        if cost(rays[i],rays[j])<1.e-7:
            i,j=max(pairs,key=lambda ij:sum(abs(x/sum(rays[ij[0]])-y/sum(rays[ij[1]])) for x,y in zip(rays[ij[0]],rays[ij[1]])))
        w=tuple(map(add,rays[i],rays[j]))
        for k in (i,j):
            use=list(rays);use[k]=w
            if not node(use,depth+1):return False
        return True
    ok=node(unit,0)
    if ok:assert counts['nodes']==2*(counts['degree']+counts['mixed']+counts['curvature']+counts['difference'])-1
    return ok,dict(counts)
def balanced(t):
    # Direct nonnegative remainder for a stationary cyclic base law.
    for d in [3,6,9,12]:
        for r in (s for s in combinations(V,5) if cycrestrict(t,s)):
            if d<len(r):continue
            for q in sums(d-len(r),len(r)):
                w=[0]*7
                for i,z in zip(r,q):w[i]=1+z
                if any(sum(w[a]*t.table[i,a,a] for a in V)!=d//3 for i in V):continue
                if any(sum(w[a]*w[b]*t.table[i,a,b] for a,b in product(V,repeat=2))*9!=5*d*d for i in V):continue
                B=[2*d//3-sum(w[a]*(t.table[i,j,a]+t.table[i,a,a]*t.table[j,a,a]) for a in V) for i,j in mons(V,2)]
                if min(B)>=0 and max(B)>0:return tuple(w),sum(B)
    return None
def process(t):
    b=balanced(t)
    if b:return 'BALANCED',*b
    a=search(t,6)
    if a:
        w,q=a
        n=sum(w)
        Q=[[5*n-9*sum(u*t.table[a,b,j] for j,u in enumerate(w)) for b in V] for a in V]
        miss=checkzero(Q)
        if miss:return "PSD",w,miss
    ok,count=repair(t,limit=150000,enhanced=True)
    return "TREE" if ok else "FAILED",count
if __name__=='__main__':
    import sys
    counts=Counter()
    for i,d,e,mode,h in read_cases(*sys.argv[1:]):
        if mode!=-1:continue
        t=Template(d,e)
        r=process(t);counts[r[0]]+=1
        print(i,d,e,*r,flush=True)
    print(counts)
