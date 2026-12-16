"""Check conditioned row capacity in a 21-term binary point quotient."""
from crosslift import *
import argparse
def inspect(s,S,c):
    L=span(S)
    assert len(s)==14 and len(verify(s,L))==14
    assert not any(y&73 for a,b,y in s)
    # Reduce all A entries by row 0 and the remaining pivot of S.
    canon=lambda a:min(a^p for p in L)
    q=[pair(canon(a),b)for a,b,y in s]
    assert len(basis(q))==14
    c['lists']+=1
    for mask,x in enumerate(span(q)):
        if not mask:continue
        r=x&-x
        j=(r.bit_length()-1)//9
        v=(x>>(9*j))&511
        t=x;repeat=True
        while t:
            if t&511 not in (0,v):
                repeat=False;break
            t>>=9
        if not repeat:continue
        assert rankone(x)
        d=len(basis(s[j][1]for j in bits(mask)))
        c[mask.bit_count(),d]+=1
        if d>=3:
            c['bad']+=1
            if c['bad']==1:print('large B',s,mask,d,flush=True)
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('label',type=int,choices=(248,249))
    args=parser.parse_args()
    l=args.label
    _,lb,S=list(tab())[l]
    assert lb==14 and S[:3]==(1,2,4)
    c=Counter()
    for row in Path(f'projected{l}.txt').read_text().splitlines():
        v=list(map(int,row.split()))
        s=list(zip(v[::3],v[1::3],v[2::3]))
        inspect(s,S,c)
    print(l,c)
if __name__=='__main__':main()
