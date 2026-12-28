"""Replay Tomar's d=3 EP3 certificate with a strict positivity test.

The source files and data are the pinned unmodified release (CC BY 4.0).
This driver changes the numerical predicate on the *exactly corrected*
multipliers to require positive definiteness, using exact integers.
"""
from hashlib import sha256
from pathlib import Path
from multiprocessing.pool import ThreadPool
from types import SimpleNamespace
from math import lcm
import sys
import flint

BASE=Path(__file__).resolve().parent.parent/'release_ep3'
DATA='certs/ep3_perd_d3.pkl.xz'
HASH='8409f87ef6670971efdec513dc28341e32e5b4f72536eca6e7b4222636ccfc5c'


def strict(Z):
    n=len(Z)
    den=lcm(*(v.denominator for row in Z for v in row))
    M=flint.fmpz_mat(n,n,[int(v*den) for row in Z for v in row])
    assert M==M.transpose()
    c=M.charpoly()
    return all(((-1)**(n-j))*c[j]>0 for j in range(n+1))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for file,digest in {
        DATA:HASH,
        'ep3core.py':'0f0d84a9ce257edbf9b0b6cbbff2690041fbd6aad18d139c8845e8edf547d450',
        'verify_perd.py':'98311b321bad13d2c2ea7d4b5469cc7c3ca519b96da17f78d74118297e7e1d62',
    }.items():
        assert sha256((BASE/file).read_bytes()).hexdigest()==digest
    sys.path.insert(0,str(BASE))
    import verify_perd as V
    V.mp=SimpleNamespace(get_context=lambda _:SimpleNamespace(Pool=ThreadPool))
    V.E.psd_charpoly=strict
    print('Testing strict positive definiteness on ALL corrected blocks',flush=True)
    assert V.verify_file(str(BASE/DATA),2)
    print('Strict positive definiteness confirmed',flush=True)
