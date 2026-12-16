"""Diagnostic for rank-16 exterior paired spaces containing an optimal span."""
from rowspace import residue
from rowext import *
from collections import Counter,defaultdict
def groups(s):
    p,k=eliminator([pair(a,b)for a,b,c in s])
    assert not k and len(p)==15
    g=defaultdict(list)
    for a in range(8,512,8):
        for b in range(1,512):g[residue(p,pair(a,b))].append((a,b))
    v=[(a,b)for a,b,c in s]
    assert sorted(v)==g.pop(0)
    return v,g
def main():
    for s in references():
        old,g=groups(s)
        print('class',Counter(map(len,g.values())))
        m=Counter();survive=Counter()
        examples={}
        for v in g.values():
            if len(v)<2:continue
            h=old+v
            _,k=eliminator([pair(a,b)for a,b in h])
            assert len(k)==len(v)-1
            act=set(i for x in k for i in bits(x))
            z=len(basis(h[j][1]for j in act))
            m[len(v),z]+=1
            for r in [17,18,19]:
                if len(h)<r or z<r-14:continue
                for sub in combinations(h,r):
                    _,q=eliminator([pair(a,b)for a,b in sub])
                    if len(q)!=r-16:continue
                    loc=set(i for x in q for i in bits(x))
                    y=len(basis(sub[j][1]for j in loc))
                    if y<r-14:continue
                    survive[r,y]+=1
                    if r>17 and (r,y) not in examples:examples[r,y]=(sub,q)
        print('profile',m,'survive',survive,flush=True)
        print('example',examples,flush=True)
if __name__=='__main__':main()
