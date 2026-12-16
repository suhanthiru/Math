"""Independent relation test on a 19-term optimum of a line quotient.

Search rank-two fibres using a four-dimensional kernel probe. Compute
simple extensions by projecting away each possible first vector. Solve
the final tangent condition using the exact Python tester on every list.
"""
from pathlib import Path
from crosslift import *
from tangent import restorations
import argparse
def extras(s,h,line):
    out=[]
    for a in range(1,512):
        if a!=min(a,a^line[0],a^line[1],a^line[2]):continue
        pivot=a.bit_length()-1
        ps=[pair(t[0]^(((t[0]>>pivot)&1)*a),t[h])for t in s]
        piv,ker=eliminator(ps)
        for delta in span(ker)[1:]:
            b=0
            for i in bits(delta):
                if s[i][0]>>pivot&1:b^=s[i][h]
            assert b and pair(a,b)==coordinates([pair(t[0],t[h])for t in s],delta)
            out.append((a,b,delta))
    assert sum(d.bit_count()==1 for a,b,d in out)==18
    return out


from collections import Counter
def main():
    c=Counter();p=Counter();r=Counter()
    for l in Path('projected478.txt').read_text().splitlines():
        t=list(map(int,l.split()))
        s=list(zip(t[0::3],t[1::3],t[2::3]))
        assert len(verify(s,[1,2,3]))==18
        n=len(set(a for a,b,d in s))
        c[n]+=1
        if n==18:pass
        for h in (2,):
            for a,b,d in extras(s,h,[1,2,3]):
                p[n,d.bit_count(),all(s[k][0]==a for k in bits(d))]+=1
                if a not in t[::3]:
                    r[h,a]+=1
    print(c,p,r)
if __name__=='__main__':main()
