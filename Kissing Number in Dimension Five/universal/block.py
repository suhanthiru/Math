"""Replay Tomar v3 dense_0_0.txt via exact integer enclosures and two PD tests."""
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import io
from pathlib import Path
import re
import sys
import tarfile

BASE = Path(__file__).resolve().parent
PREFIX = '13c0c6926795afa2d21a8232539088c5adcd2ddcb0566445c038050daea786ea'
WHOLE = 'abe0c8f9e432766e64a853d9bd23c68590501531e0ab81897ae85aa7b16c57dd'
BLOCK = 'd48ca700d122699f588743a342dbf3e3d1564c35b75196e86abd7572f98164a7'
N = 13


def check(cond, why):
    if not cond:
        raise ValueError(why)


def read(path=None):
    if path is None:
        buf = b''.join((BASE / name).read_bytes() for name in ['proof_part.tgz', 'proof_cont.part'])
    else:
        # A full archive may be supplied to authenticate the release digest.
        with open(path,'rb') as f:
            buf = f.read(7*1024**2)
            h = sha256(buf)
            while part := f.read(1024**2):
                h.update(part)
            check(h.hexdigest()==WHOLE, "full v3 digest")
    check(sha256(buf).hexdigest()==PREFIX, "first 7 MiB digest")
    with tarfile.open(fileobj=io.BytesIO(buf), mode='r|gz') as src:
        for item in src:
            if item.name == 'proofs/5_43/dense_0_0.txt':
                data = src.extractfile(item).read()
                break
        else:
            raise ValueError("block missing")
    check(sha256(data).hexdigest()==BLOCK, "trivial block digest")
    dim, *lines = data.splitlines()
    check(dim == b'13 13' and len(lines)==N, "matrix shape")
    rows = [s.split() for s in lines]
    check(all(len(row)==N for row in rows), "row shape")
    check(rows==list(map(list,zip(*rows))), "symmetry")
    check(rows[0][0]==b'4399//100' and 43*100 < 4399 < 44*100, "objective")
    for row in rows:
        for s in row:
            check(re.fullmatch(rb'-?\d+//[1-9]\d*',s), "rational syntax")
    return rows


def scaled_enclosure(rows,scale,convert):
    # Exact floor. Each discarded part is in [0,1), hence adding NI
    # to the omitted matrix makes it positive definite.
    out = [[0]*N for _ in range(N)]
    for i in range(N):
        for j in range(i+1):
            num,den = [convert(x.decode('ascii')) for x in rows[i][j].split(b'//')]
            f = (scale*num)//den
            check(f*den <= scale*num < (f+1)*den, "enclosure")
            out[i][j] = out[j][i] = f - N*(i==j)
    return out


def bareiss(a):
    prev = 1
    for j in range(N):
        pivot = a[j][j]
        check(pivot>0, "nonpositive principal minor")
        for k in range(j+1,N):
            for l in range(j+1,N):
                a[k][l], rem = divmod(a[k][l]*pivot - a[k][j]*a[j][l], prev)
                check(rem==0, "Bareiss division")
        prev = pivot
    print("Bareiss: all 13 leading minors positive, determinant bits",prev.bit_length())


def schur(a):
    a = [list(map(Fraction,row)) for row in a]
    while a:
        pivot = a[-1][-1]
        check(pivot > 0, "nonpositive reverse Schur pivot")
        a = [[x - row[-1]*y/pivot for x,y in zip(row[:-1],a[-1][:-1])] for row in a[:-1]]
    print("Reverse Schur: all 13 rational pivots positive")


def parse(s):
    # Avoid runtime limits for 45,000-digit strings.
    if s.startswith('-'):
        return -parse(s[1:])
    chunks = [s[i:i+2500] for i in range(0,len(s),2500)]
    n = 0
    for chunk in chunks:
        n = n * 10**len(chunk) + int(chunk)
    return n


if __name__=='__main__':
    rows = read(*sys.argv[1:])
    bareiss(scaled_enclosure(rows,2**128,parse))
    schur(scaled_enclosure(rows,10**32,lambda x:int(Decimal(x))))
    print("PASS dense_0_0 PD, objective 4399/100 strictly between 43 and 44")
