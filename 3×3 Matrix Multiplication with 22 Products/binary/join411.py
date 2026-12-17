"""Finalize the split proof run only when both segments ended completely."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
assert __debug__
f=D/'lift411.work';tail=D/'tail411.work'
assert (D/'tail411.hit').stat().st_size==(D/'lift411.hit').stat().st_size==0
a=f.read_bytes();b=tail.read_bytes()
def edges(x):
    t=x.splitlines()
    for i in range(1,len(t)):assert t[i-1].split()[2]==t[i].split()[1]
    return int(t[0].split()[1]),int(t[-1].split()[2])
assert edges(b)==(43520,48761)
if edges(a)==(0,43520):
    assert a.endswith(b'\n') and edges(a+b)==(0,48761)
    with f.open('ab')as fp:fp.write(b)
else:assert edges(a)==(0,48761)and a.endswith(b)
print('Complete',edges(f.read_bytes()))

