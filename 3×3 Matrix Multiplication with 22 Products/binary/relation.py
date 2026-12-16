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
    assert sum(d.bit_count()==1 for a,b,d in out)==len(s)
    return out

def check(s,line,counts,seen,full):
    assert len(s)==len(verify(s,line))==19
    tests={h:extras(s,h,line)for h in (1,2)}
    for h,l in tests.items():
        counts[h,'total']+=len(l)
        counts[h,'extras']+=len(l)-19
        counts[h,'large']+=sum(t.bit_count()>2 for a,b,t in l)
    pp=[pair(b,c)for a,b,c in s];assert len(basis(pp))==19
    el=Probe(pp);counts['seeds']+=1
    for p,q in zip(line,line[1:]+line[:1]):
        f=dual(q,p)
        initial=sum(dot(t[0],f)<<i for i,t in enumerate(s))
        for mask,M in el.fiber(aff(s,f)).items():
            counts['rank2']+=1
            # Remove each simple summand of M in all six possible ways.
            for h in (1,2):
                by={}
                for split in splits(M):
                    for (u,v),(b,c)in [split,split[::-1]]:
                        d,w=(u,v)if h==1 else (v,u)
                        by.setdefault(d,[]).append((w,b,c))
                assert len(by)==3 and all(len(t)==2 for t in by.values())
                for a0,v0,delta in tests[h]:
                    for eps in (0,1):
                        a=a0^(q*eps)
                        index=coordinates([t[h]for t in s],delta&(initial^mask))^(dot(a,f)*v0)
                        for w,b,c in by.get(index,[]):
                            t=[list(t)for t in s]
                            for i in bits(delta):t[i][3-h]^=w
                            for i in bits(mask):t[i][0]^=q
                            t.append((a,v0,w)if h==1 else(a,w,v0));t.append((q,b,c))
                            counts[h,'matches']+=1
                            # Every term can be distinguished, including those
                            # off the chosen line. The ordering does not matter.
                            key=(p,tuple(sorted((min(r,p^r),j,k)for r,j,k in t)))
                            if key not in seen:
                                seen.add(key)
                                if full:assert not any(restorations(t,p)),(p,t)
                                else:assert len(verify(t,[p]))==21
def run(label,src,full=True):
    base={481:20,482:84,483:160}[label]
    l=[1,base,base^1];cnt=Counter();seen=set()
    for row in src.read_text(encoding='utf-8-sig').splitlines():
        w=list(map(int,row.split()))
        s=list(zip(w[::3],w[1::3],w[2::3]))
        check(s,l,cnt,seen,full)
    print(label,'independent',cnt,'distinct fixed coordinates',len(seen),flush=True)
    return cnt,len(seen)
if __name__=='__main__':
    assert __debug__
    args=argparse.ArgumentParser()
    args.add_argument('labels',nargs='*',type=int)
    args.add_argument('--quotient-only',action='store_true')
    a=args.parse_args()
    for label in a.labels or [482,483,481]:
        run(label,Path(f'projected{label}.txt'),not a.quotient_only)

