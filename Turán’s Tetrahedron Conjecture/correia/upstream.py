"""Optional cross-comparison with pinned Zenodo checker (Windows-compatible).
Runs the published logic after dropping Linux resource management and peak-RSS
output. Add an exact multiset check of (e, D L1, D L3, D L5, D T)."""
from hashlib import sha256
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")
path=Path("verify_turan_3graph.py")
source=path.read_bytes()
if sha256(source).hexdigest()!="c4e2dc052ed164534e452db3b2f7a31483b38b657ed83ee34eed92f75f51dec1":
    raise ValueError("Upstream checker SHA-256 mismatch")
s=source.decode("utf-8")
def change(old,new):
    global s
    assert s.count(old)==1
    s=s.replace(old,new)
change("import resource\nresource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))","")
change('"peak KiB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,','')
change("val = sum(terms) + m * (D // 35)", "compare(m,terms)\n        val = sum(terms) + m * (D // 35)")

def record(m,terms):
    return bytes([m])+b''.join(t.to_bytes(16,'little',signed=True) for t in terms)

counts=Counter()
with open("hosts.txt",encoding="ascii") as hosts:
    for line in hosts:
        h,a,b,c,wb,ws,_=map(int,line.split())
        counts[record(h.bit_count(),(a,b,c,60*(100000*wb-55731*ws)))]+=1

def compare(m,terms):
    key=record(m,terms)
    assert counts[key]>0
    counts[key]-=1
    if counts[key]==0:
        del counts[key]

exec(compile(s,str(path),"exec"),dict(__file__=str(path),__name__="__main__",compare=compare))
assert not counts
print("Exact cross-implementation multiset match for all (e,DL1,DL3,DL5,DT)")
