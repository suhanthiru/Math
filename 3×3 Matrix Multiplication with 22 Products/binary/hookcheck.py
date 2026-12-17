"""Check a sharp binary block witness and the hook quotient geometry.
With --find search the binary scheme archive and store the first witness.
No archive is needed to recheck the resulting list.
"""
from geo import *
from upper import verify
from stats import reps
import json,sys
D=Path(__file__).resolve().parent
FILE=D/'proofs'/'block-seven.json'
def actionset():
    l={}
    for a in GL:l.setdefault(a>>6,a)
    assert len(l)==7
    return [(u,v,l[u],inv[tr(l[v])])for u in l for v in l]
def search():
    rows=actionset()
    classes=[[]for _ in range(512)]
    for i,(u,v,x,y)in enumerate(rows):
        for a in range(1,512):
            if mul(mul(x,a),inv[y])&484==0:classes[a].append(i)
    for j,s in enumerate(reps()):
        for k in range(3):
            ct=Counter(i for t in s for i in classes[t[k]])
            for i,n in ct.items():
                if n>=7:
                    u,v,x,y=rows[i]
                    r=[action(x,y,I,t[k:]+t[:k])for t in s]
                    return dict(field='F2',convention='trace, row major, low bit first',archive_index=j,cycle=k,change=[x,y,I],terms=r)
    raise ValueError('No sharp example in this archive')
def check(a):
    s=a['terms']
    assert len(s)==23 and min(min(t)for t in s)>0 and max(max(t)for t in s)<512
    assert len(verify(s,[]))==23
    for i,j,k in product(range(9),repeat=3):
        val=sum(((x>>i)&(y>>j)&(z>>k)&1)for x,y,z in s)
        assert (val&1)==(i%3==j//3 and j%3==k//3 and k%3==i//3)
    rows=list(tab());U=set(span([1,2,8,16]))
    assert set(span(rows[250][2]))==U and rows[250][1]==15
    assert 484==511^(1|2|8|16)
    assert sum(x in U for x,y,z in s)==7
    assert rank(273)==3
    U0=set(span([4,32,64,128,256]))
    assert rows[87][1]==11
    # Rotate the complement of the first row and column to the top left.
    p=2+32+64
    assert p in GL
    assert {mul(mul(p,x),inv[p])for x in span(rows[87][2])}==U0
    print('All 729 entries verified. Seven terms in block 250. Source',a['archive_index'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    if '--find'in sys.argv:
        a=search();check(a)
        FILE.write_text(json.dumps(a,indent=1)+'\n',encoding='ascii')
    check(json.loads(FILE.read_text()))
