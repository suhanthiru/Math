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
from pathlib import Path
def main():
    root=Path(__file__).resolve().parent
    path=Path(__import__('sys').argv[1])if len(__import__('sys').argv)>1 else root/'rowsets.txt'
    with path.open('w',encoding='ascii',newline='\n')as fp:
        for who,s in enumerate(references()):
            assert len(verify(s,range(8)))==15
            old,g=groups(s)
            stats=Counter();tested=Counter()
            tar=[0]*9
            for a,b,c in s:
                for j in bits(c):tar[j]^=pair(a,b)
            for v in g.values():
                if len(v)<2:continue
                h=old+v
                assert len(h)<=21
                for n in range(17,len(h)+1):
                    for subset in combinations(h,n):
                        basis1,k=eliminator([pair(a,b)for a,b in subset])
                        if len(k)!=n-16:continue
                        tested[n]+=1
                        loc=set(i for x in k for i in bits(x))
                        y=len(basis(subset[j][1]for j in loc))
                        # 23-n interior B directions. The remaining directions
                        # on column zero must come from this relation support.
                        if y<n-14:continue
                        assert (n,y)in ((17,3),(17,4),(18,4))
                        sol=[solve(basis1,q)for q in tar]
                        assert all(x is not None for x in sol)
                        assert sol[0]==sol[3]==sol[6]==0
                        cols=[sum((x>>j&1)<<i for i,x in enumerate(sol))for j in range(n)]
                        print(who,n,y,*k,*(q for ((a,b),c) in zip(subset,cols)for q in (a,b,c)),file=fp)
                        stats[n,y]+=1
            print(who,'tested',sorted(tested.items()),'accepted',sorted(stats.items()),flush=True)
            assert [stats[17,3],stats[17,4],stats[18,4]]==[[87,9,69],[50,3,23]][who]
if __name__=='__main__':main()
