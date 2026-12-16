"""Second exact check of the same kernels using the infinitesimal Haar identity."""
from collections import Counter
from fractions import Fraction as Rat
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod, lcm
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parent


def insist(flag,reason):
    if not flag:
        raise ArithmeticError(reason)


@cache
def moment(a,b,c,d):
    # On O(5), sum of squares of left rotation derivatives. See README.
    if a:
        u = (a-1)*moment(a-2,b,c,d) if a>1 else 0
        v = d*moment(a-1,b+1,c+1,d-1) if d else 0
        return Rat(u-v,3+a+b+c)
    if d:
        return moment(d,c,b,0)
    if b%2 or c%2:
        return Rat(0)
    def sphere4(n):
        return Rat(prod(range(1,n,2)),prod(range(4,4+n,2)))
    return sphere4(b)*sphere4(c)*Rat(prod(range(4,4+b+c,2)),prod(range(5,5+b+c,2)))


@cache
def mat(e):
    v = moment(*e)*factorial(42)
    insist(v.denominator==1,"integrality")
    return v.numerator


@cache
def lower_tests(d):
    # All row/column signs checked explicitly before this filter.
    return [(a,b,c,e) for a in range(d) for b in range(d-a)
            for c in range(d-a-b) for e in range(d-a-b-c)
            if (a+b+d)%2==(a+c+d)%2==(b+e)%2==(c+e)%2==0]


def top(n,b,i,j):
    # x1 on n-i factors and x2 on i factors. Mark y2 by z.
    # Extract z^j in (H11+z H12)^(n-i) (H21+z H22)^i.
    v = Counter()
    for k in range(n-i+1):
        for m in range(i+1):
            if k+m==j:
                v[n-i-k,i-m,k,m] = Rat(comb(n-i,k)*comb(i,m),comb(n,j))
    for _ in range(b):
        nxt = Counter()
        for (p,q,r,s),c in v.items():
            nxt[p+1,q,r,s+1] += c
            nxt[p,q+1,r+1,s] -= c
        v = nxt
    return {e:t for e,t in v.items() if t}


def run(limit=14):
    checksum = (ROOT/'zonalstore_5.sha256').read_bytes()
    insist(sha256(checksum).hexdigest()=='7b38f1da674cdcbebf0a38c3e254973caf6375f208ac7f03bad8b58af43a55ec',"hash list")
    names = {name:hexd for hexd,name in (l.split(None,1) for l in checksum.decode().splitlines())}
    saved = {}
    with tarfile.open(ROOT/'zonal_5.tgz') as tf:
        for entry in tf:
            if not entry.isfile():
                continue
            name = entry.name.split('/')[-1]
            raw = tf.extractfile(entry).read()
            insist(sha256(raw).hexdigest()==names.pop(name), name)
            saved[name] = raw
    insist(not names and len(saved)==1115, "file coverage")
    n = 0
    for a in range(limit+1):
        for b in range(min(a,limit-a)+1):
            d = a+b
            factor = None
            for i in range(a-b+1):
                for j in range(i+1):
                    if (i+b)%2 or (j+b)%2:
                        continue
                    name = f'pol-5-2-[{a}, {b}]-{i}-{j}.txt'
                    p = {}
                    for line in saved[name].splitlines():
                        items = line.split()
                        e = tuple(int(x) for x in items[:-1])
                        insist(e not in p and min(e)>=0, name)
                        p[e] = Rat(*map(int,items[-1].split(b'//')))
                    lead = top(a-b,b,i,j)
                    if factor is None:
                        k0 = min(lead)
                        factor = p[k0]/lead[k0]
                    insist(factor>0 and {k:v*factor for k,v in lead.items()}==
                           {e:v for e,v in p.items() if sum(e)>=d},name)
                    for (u,v,w,x),coef in p.items():
                        gaps = (a-i-u-w,b+i-v-x,a-j-u-v,b+j-w-x)
                        insist(all(t>=0 and t%2==0 for t in gaps),name)
                        if i==j:
                            insist(coef==p[u,w,v,x],name)
                    L = lcm(*(c.denominator for c in p.values()))
                    data = [(e,int(c*L)) for e,c in p.items()]
                    for r,s,t,h in lower_tests(d):
                        val = sum(c*mat((r+x,s+y,t+z,h+w)) for (x,y,z,w),c in data)
                        insist(val==0,name)
                    n += 1
    print(f"PASS second projection audit of {n} files through degree {limit}")
    print("All 1115 Nyam-Osor checksums matched Tomar v3.")


if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 14)
