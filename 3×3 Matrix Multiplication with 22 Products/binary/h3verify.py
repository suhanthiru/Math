"""Small self-contained positive controls for the missing-point inequality."""
import itertools,json
from pathlib import Path
def rows(a):return [(a>>(3*i))&7 for i in range(3)]
def transpose(a):return sum(((a>>(3*i+j))&1)<<(3*j+i)for i in range(3)for j in range(3))
def span(v):
    x={0}
    for t in v:x.update({j^t for j in x})
    return x
def rk(a):return len(span(rows(a))).bit_length()-1
def main():
    if not __debug__:raise ValueError('Enable assertions')
    examples=json.loads(Path(__file__).with_name('h3point.json').read_text())
    assert len(examples)==4
    for obj in examples:
        r=obj['terms']
        assert len(r)==23 and all(0<x<512 for t in r for x in t)
        for i,j,k in itertools.product(range(9),repeat=3):
            y=sum(((a>>i)&(b>>j)&(c>>k)&1) for a,b,c in r)
            assert (y&1)==int(i%3==j//3 and j%3==k//3 and k%3==i//3)
        s=[(min((a,a^1),key=rk),b,c)for a,b,c in r if a!=1]
        assert len(s)==21
        assert sum(min(rk(a),2) for a,b,c in s)==24
        assert all(rk(a)<=2 for a,b,c in s)
        h=[]
        for a,b,c in s:
            if 1 in span(rows(a)):assert transpose(c)&7==0
            if 1 in span(rows(transpose(a))):assert b&7==0
            if rk(a)==2:
                if rk(a^1)==2:assert (1 in span(rows(a)))!=(1 in span(rows(transpose(a))))
                if rk(a^1)==2:assert min(rk(b),rk(c))>=2
                if rk(a^1)==3 and (b&7==0 or transpose(c)&7==0):
                    assert min(rk(b),rk(c))>=2
                h.append(483 if rk(a^1)==3 else 481)
        assert sorted(h)==obj['labels']
        assert sum(1 for a,b,c in s if rk(a)==2)==3
        assert all((sum(((b>>i)&(c>>(3*j))&a&1) for a,b,c in s)&1)==0 for i,j in itertools.product(range(3),repeat=2))
        print(obj['record'],sorted(h),'729 entries, 21 exterior terms, 3 high')
if __name__=='__main__':main()

