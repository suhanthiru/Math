"""Classify exterior paired spans containing a full optimal subspace."""
from rowext import *
def residue(p,v):
    for j in sorted(p,reverse=True):
        if (v>>j)&1:v^=p[j][0]
    return v
def search(s):
    p,k=eliminator([pair(a,b)for a,b,c in s])
    assert not k and len(p)==15
    groups=defaultdict(list)
    for a in range(8,512,8):
        for b in range(1,512):
            groups[residue(p,pair(a,b))].append((a,b))
    P=[(a,b)for a,b,c in s]
    assert sorted(P)==groups.pop(0)
    print('sizes',Counter(map(len,groups.values())),flush=True)
    cnt=Counter()
    for v in groups.values():
        if len(v)<2:continue
        for h in combinations(P+v,17):
            x,k=eliminator([pair(*t)for t in h])
            if len(k)!=1:continue
            D=k[0]
            if len(basis(h[j][1] for j in bits(D)))<3:continue
            cnt[len(v),len(set(h)&set(P)),D.bit_count()]+=1
            yield h,x,D
    print(cnt,flush=True)

def restore(s):
    L=[0]*9
    for a,b,c in s:
        for j in bits(c):L[j]^=pair(a,b)
    for h,x,D in search(s):
        v=[solve(x,l)for l in L]
        assert None not in v and all(not v[i]for i in [0,3,6])
        C=[sum((m>>i&1)<<j for j,m in enumerate(v)) for i in range(17)]
        for y in range(1,512):
            d=tr(y)&7
            if not d:continue
            # Add columns of C at index 0 to either of the other columns
            # using the shear preserving row 0 and acting trivially modulo it.
            j=3*((d&-d).bit_length()-1)
            if (y>>j)&6:continue
            w=[(a,b,C[i]^((D>>i&1)*y))for i,(a,b) in enumerate(h)]
            assert all(z for a,b,z in w)
            yield w,d
def main():
    for s in references():
        cnt=Counter();digest=sha256();uniq=set()
        for w,d in restore(s):
            cnt['cases']+=1
            for w,y,k in possible(w,d,cnt):
                for num,t in enumerate(bases(w,d,y,k,cnt)):
                    if not num:
                        cnt['liftable']+=1
                        if cnt['liftable']==1:print('example',t,flush=True)
                    out=[(a,b,tr(c))for a,b,c in t]
                    assert not residual(out) and len(t)==23
                    if list(collisions(out)):
                        print('W',t,flush=True);raise ValueError("inspect hit")
                    entry=struct.pack('<69H',*(x for term in sorted(t)for x in term))
                    uniq.add(entry)
        for entry in sorted(uniq):digest.update(entry)
        print('count',len(uniq),'hash',digest.hexdigest(),flush=True)
        print(cnt,flush=True)
if __name__=='__main__':main()
