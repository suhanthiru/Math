"""Finite extension test for exterior paired spans containing an optimal list."""
from crosslift import *
from rect import references
def bd(b,d):
    return sum(dot(r,d)<<j for j,r in enumerate(f3(b)))
def ed(d):
    return sum(1<<(3*j) for j in bits(d))
def projected(s,cnt):
    a,b,c=zip(*s)
    assert len(s)==15 and len(verify(s,range(8)))==15
    ps=[pair(u,v)for u,v,w in s]
    assert len(basis(ps))==15
    for mask,m in enumerate(span(ps)):
        if not m or mask.bit_count()<3:continue
        if not rank_at_most_two(m):continue
        assert not rankone(m)
        cnt['rank2']+=1
        if len(basis(b[j]for j in bits(mask)))<3:continue
        cnt['use']+=1
        for p,q in splits(m):
            assert len(basis(ps+[pair(*p),pair(*q)]))==16
            for y in range(1,512):
                if not (y&73):continue
                v=[(u,x,w^((mask>>j&1)*y))for j,(u,x,w)in enumerate(s)]+[(*p,y),(*q,y)]
                d=tr(y)&7
                assert d and ed(d)==(y&73)
                cnt['cases']+=1
                yield v,d

def possible(w,d,cnt):
    V=[pair(bd(b,d),c)for a,b,c in w]
    p,k=eliminator(V)
    y=[solve(p,pair(1<<j,ed(d)))for j in range(3)]
    if None in y:return
    cnt['feasible']+=1
    cnt['null',len(k)]+=1
    yield w,y,k


from itertools import combinations
def bases(w,d,y,k,cnt):
    u,v,z=zip(*w)
    p=[pair(b,c)for a,b,c in w]
    xs=[(m,coordinates(p,m))for m in span(k)]
    choices=[[(m^q,n^target(1<<j)^coordinates(p,q))for m,n in xs]for j,q in enumerate(y)]
    pivot=d&-d
    tests=[]
    for a in range(1,8):
        for c in range(1,8):
            if c&pivot:continue
            tests.append((a,sum(c<<(3*j)for j in bits(a))))
    assert len(tests)==21
    for opt in product(*choices):
        cnt['tried']+=1
        masks,top=zip(*opt)
        def value(x):
            return sum(((m>>(9*x))&511)<<(9*j)for j,m in enumerate(top))
        cols=[value(i)for i in range(9)]
        assert len(basis(cols))==6
        singles=[]
        for a,l in tests:
            t=coordinates(cols,l)
            r,s,h=t&511,(t>>9)&511,t>>18
            if (r if a&1 else 0)!=r or (s if a&2 else 0)!=s or (h if a&4 else 0)!=h:continue
            c=r|s|h
            if (r and c!=r)or(s and c!=s)or(h and c!=h):continue
            assert c and pair(a,c)==t
            singles.append((a,c,t))
        cnt['available',len(singles)]+=1
        for terms in combinations(singles,6):
            e,n=eliminator([t for a,c,t in terms])
            if n:continue
            sols=[solve(e,col) for col in cols]
            assert None not in sols
            inside=[(a,sum(((x>>i)&1)<<j for j,x in enumerate(sols)),c)for i,(a,c,t)in enumerate(terms)]
            assert all(b and bd(b,d)==0 for a,b,c in inside)
            outside=[(a^sum(((x>>i)&1)<<j for j,x in enumerate(masks)),b,c)for i,(a,b,c)in enumerate(w)]
            h=inside+outside
            cnt['cert']+=1
            assert len(h)==23
            yield h

def main():
    for s in references():
        cnt=Counter();example=None
        for w,d in projected(s,cnt):
            for w,y,k in possible(w,d,cnt):
                for t in bases(w,d,y,k,cnt):
                    out=[(a,b,tr(c))for a,b,c in t]
                    assert not residual(out)
                    if not example:example=t;print('example',example,flush=True)
                    if list(collisions(out)):print('W',t,flush=True);raise ValueError('W')
        print(cnt,flush=True)
if __name__=='__main__':main()
