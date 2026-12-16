"""Audit support for a 2-adic collision in the Kauers binary catalogue.
Python 3.10+. Reads a hash-checked archive in memory, never extracts files.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from itertools import product
from struct import pack
import tarfile, re, json

DIGEST = 'bfe79080120ab9eb55e04126d943df7b2c279544bf13ba623488a1f527ca1923'
ARCHIVE = Path(__file__).with_name('333x23.tgz')
D = {f'{l}{i+1}{j+1}'.encode(): 1 << (3*i+j if l != 'c' else 3*j+i)
     for l in 'abc' for i,j in product(range(3),repeat=2)}
FACTORS = re.compile(rb'\(([^)]+)\)')
def parse(data):
    fac = [sum(D[t] for t in v.split(b' + ')) for v in FACTORS.findall(data)]
    assert len(fac)==69
    return list(zip(fac[::3],fac[1::3],fac[2::3]))

def bits(x):
    while x:
        i = x & -x
        yield i.bit_length()-1
        x ^= i

# Bit k+9*j+81*i records the (i,j,k) entry.
def atom(a,b,c):
    bc = sum(c << (9*j) for j in bits(b))
    return sum(bc << (81*i) for i in bits(a))

T = sum(1 << (81*(3*i+j)+9*(3*j+k)+(3*i+k)) for i,j,k in product(range(3),repeat=3))

def residual(s):
    rem = T
    for t in s:
        rem ^= atom(*t)
    return rem

def repair(s):
    rem = residual(s)
    if rem == 0:
        return s, None
    delta = [0,0,0]
    for z in bits(rem):
        for h,q in enumerate((z//81,z//9%9,z%9)):
            delta[h] |= 1<<q
    assert atom(*delta)==rem
    for i,t in enumerate(s):
        for j in range(3):
            if all(t[k]==delta[k] for k in range(3) if k!=j):
                w=list(t)
                w[j]^=delta[j]
                new=s[:i]+[tuple(w)]+s[i+1:]
                assert w[j] and residual(new)==0
                return new, (i,j,delta[j])
    raise ValueError("no repair")

def collisions(s):
    # If all three projected triples have distinct factors spanning planes,
    # local changes of basis give e^3+f^3+(e+f)^3, with all nonzero slices
    # of rank 2. A W has a rank-one slice, so start at a repeated factor.
    tested = set()
    for h in range(3):
        lookup = {}
        for i,r in enumerate(s):
            a,b,c = r[h],r[h-2],r[h-1]
            if a in lookup:
                j = lookup[a]
                d,e = s[j][h-2],s[j][h-1]
                for k,t in enumerate(s):
                    if t[h]==a or t[h-2] not in (b,d,b^d) or t[h-1] not in (c,e,c^e): continue
                    ix = tuple(sorted((i,j,k)))
                    if ix in tested: continue
                    tested.add(ix)
                    val = atom(*r)^atom(*s[j])^atom(*t)
                    pairs = [list(dict.fromkeys(col))[:2] for col in zip(r,s[j],t)]
                    for (u,x),(v,y),(w,z) in product(*[[(p,q),(q,p),(p^q,p)] for p,q in pairs]):
                        W = atom(x,v,w)^atom(u,y,w)^atom(u,v,z)
                        diff = W^val
                        if diff in (0,atom(u,v,w)):
                            yield ix, (u,v,w), (x^u if diff else x,y,z)
                            break
            # Point capacity <=2, so this cannot overwrite an earlier pair.
            lookup[a] = i

def records():
    assert sha256(ARCHIVE.read_bytes()).hexdigest()==DIGEST
    with tarfile.open(ARCHIVE,mode='r:gz') as tar:
        for m in tar:
            if m.isfile():
                s = parse(tar.extractfile(m).read())
                yield (m.name, *repair(s))

if __name__=='__main__':
    hist = Counter()
    fixed=0
    with open('schemes.bin','wb') as out:
        for n,(name,s,edit) in enumerate(records(),1):
            fixed+=int(edit is not None)
            hits=list(collisions(s))
            hist[len(hits)]+=1
            assert not hits
            out.write(pack('<69H',*(v for term in s for v in term)))
    print(n,hist, 'repairs',fixed)
    assert (n,fixed)==(64159,1920)
