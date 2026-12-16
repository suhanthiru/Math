"""Five products in a binary line. Independent 5-dimensional probe proof."""
from crosslift import *
from itertools import combinations,product
import json,sys

def rank3(m):
    rows={}
    while m:
        t=m&511;m>>=9
        while t:
            j=t.bit_length()-1
            if j in rows:t^=rows[j]
            else:
                if len(rows)==3:return False
                rows[j]=t
                break
    assert len(rows)==3
    return True

def peels(m):
    # All rank-one matrices with factors in the column and row spaces.
    # Keep the 28 that reduce rank three to two.
    hs=span(basis((m>>(9*j))&511 for j in range(9)))[1:]
    vs=span(basis(evaluate(m,1<<j)for j in range(9)))[1:]
    assert len(hs)==len(vs)==7
    out={}
    for b,c in product(vs,hs):
        q=m^pair(b,c)
        if rank_at_most_two(q):out[b,c]=q
    assert len(out)==28
    return out

def options(s,L,counts):
    Q=[pair(b,c)for a,b,c in s]
    assert len(s)==len(basis(Q))==len(verify(s,L))==18
    fs={p:dual(next(u for u in L if u!=p),p)for p in L}
    M={p:aff(s,f)for p,f in fs.items()}
    # Rank three forces a kernel plane in any fixed five-space.
    probe=[345,191,234,19,137]
    assert len(basis(probe))==5
    pts=span(probe)[1:]
    tests={u:[evaluate(q,u)for q in Q]for u in pts}
    res={p:{u:evaluate(m,u)for u in pts}for p,m in M.items()}
    distinct={p:{}for p in L}
    tried=0
    for u,v in combinations(sorted(pts),2):
        if u^v<v:continue
        tried+=1
        piv,free=eliminator([x|(y<<9)for x,y in zip(tests[u],tests[v])])
        for p,m in M.items():
            mask=solve(piv,res[p][u]|res[p][v]<<9)
            if mask is None:continue
            for x in span(free):
                z=x^mask
                if z in distinct[p]:continue
                value=m^coordinates(Q,z)
                if rank3(value):distinct[p][z]=value
    assert tried==155
    out={p:defaultdict(list) for p in L}
    for p,vs in distinct.items():
        counts['rank3']+=len(vs)
        for z,m in vs.items():
            for k,D in peels(m).items():out[p][k].append((z,D))
    return out

def whole(s,L,cnt):
    branch=options(s,L,cnt)
    for p,q in combinations(L,2):
        # The singleton has first factor p+q. Its matrix contributes
        # to both of the slices with respective kernel points q and p.
        X,Y=branch[q],branch[p]
        for b,c in X.keys()&Y.keys():
            for z,m in X[b,c]:
                for w,n in Y[b,c]:
                    cnt['shared']+=1
                    partial=[(a^(p*(z>>j&1))^(q*(w>>j&1)),v,u)for j,(a,v,u)in enumerate(s)]
                    for (h,k),(r,t)in product(splits(m),splits(n)):
                        yield partial+[(p^q,b,c),(p,*h),(p,*k),(q,*r),(q,*t)]

def check5(path):
    h=Counter();unique=set()
    for row in Path(path).read_text(encoding='utf-8-sig').splitlines():
        v=list(map(int,row.split()));assert len(v)==54
        s=list(zip(v[::3],v[1::3],v[2::3]))
        # For the class-478 line, a third factor in the coset of
        # 4 puts eight in the common row. This is independently impossible.
        assert sum(a in (4,5,6,7)for a,b,c in s)<=2
        h['profiles']+=1
        for t in whole(s,[1,2,3],h):
            h['lifts']+=1
            out=[(a,b,tr(c))for a,b,c in t]
            assert not residual(out)
            assert not list(collisions(out)),t
            unique.add(struct.pack('<69H',*(x for term in sorted(t)for x in term)))
        if h['profiles']%50==0:print('progress',dict(h),flush=True)
    h['distinct']=len(unique)
    digest=sha256(b''.join(sorted(unique))).hexdigest()
    print('totals',dict(h),'SHA256',digest)
    return h,digest
if __name__=='__main__':
    check5(sys.argv[1] if len(sys.argv)>1 else 'viable478.txt')

