"""Join all independently verified shard pairs. Python >=3.9, stdlib."""
import sys
import math
from collections import Counter
from pathlib import Path
def fields(p):
    tokens=p.read_text().split()
    assert len(tokens)%2==0 and len(set(tokens[::2]))*2==len(tokens)
    return dict(zip(tokens[::2],map(int,tokens[1::2])))
def pending(p,large):
    seen=set()
    for row in p.read_text().splitlines():
        u=tuple(map(int,row.split()))
        assert len(u)==3+large and u[:3] not in seen
        seen.add(u[:3])
    return seen
def main(cat,root,modulus,lo,hi):
    N,rem=Path(cat).stat().st_size//12,Path(cat).stat().st_size%12
    assert not rem and N>=modulus>0 and 0<=lo<=hi<=7
    total=Counter()
    for s in range(modulus):
        base=Path(root)/str(s)
        a,b=(fields(base.with_suffix(ext)) for ext in ('.summary','.checked'))
        for k in ('shard','modulus','limit','total','records','mass','deferred'):
            assert a[k]==b[k],(s,k)
        assert (a['shard'],a['modulus'],a['limit'],a['total'])==(s,modulus,0,N)
        assert a['records']==a['grouped']+a['expanded']==b['grouped']+b['expanded']==(N-1-s)//modulus+1
        assert a['grouped']+a['maximal']==b['checks']
        unresolved=pending(base.with_suffix('.open'),1)
        assert len(unresolved)==b['deferred'] and unresolved==pending(base.with_suffix('.pending'),0)
        for i,r,h in unresolved:
            assert 0<=i<N and i%modulus==s and 0<=h<1<<56 and 0<=r<1<<64
        total.update(b)
    assert total['mass']==sum(math.comb(28,k)*2**(28-k) for k in range(lo,hi+1))
    assert total['records']==N
    print('Verified merge', {k:total[k] for k in ('records','mass','checks','nodes','deferred')})
    return int(total['deferred']!=0)
if __name__=='__main__':
    if not __debug__: raise SystemExit("Do not disable assertions")
    raise SystemExit(main(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:])))
