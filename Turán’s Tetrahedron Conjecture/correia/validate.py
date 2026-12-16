"""Independent integer verification of a candidate on regenerated hosts.
From correia/ run:
    rustc --edition=2021 -O -C overflow-checks=yes cuts.rs
    python -I -B validate.py ../candidate.json
"""
import hashlib
import json
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required')
D=63_000_000_000_000_000_000
C=100_000_000_000
F=10**12
T=D*F**2
wc=T//(105*C)
zc=T//(7*720*1000**2*F)
assert wc*105*C==zc*7*720*1000**2*F==T

def verify(file):
    cand=file.read_bytes()
    print("SHA-256",file,hashlib.sha256(cand).hexdigest(),flush=True)
    data=json.loads(cand)
    assert len(data['shift'])==3
    assert all(type(v) is int for v in data['shift']+list(data['delta'].values()))
    shifts=[(F+x)**2 for x in data['shift']]
    cert=Path("cert.bin").read_bytes()
    assert hashlib.sha256(cert).hexdigest()=="0ff0295da1296d8c00cf8a8f3ca0912c6a2412070ea865a375e7ff03e2f08029"
    orig=struct.unpack_from('<5120q',cert)
    weights=[w+data['delta'][str(w)] for w in orig]
    rows=[weights,[len(data['hessian'])]]
    for j,z,k in data['hessian']:
        assert len(z)==6 and all(type(a) is int for a in [j,k,*z]) and k>=0
        rows.append([j,*z,k])
    assert hashlib.sha256(Path("hosts.txt").read_bytes()).hexdigest()=="feb59aadc7ff8fced3634beeebd05645f92ffd01f8427f2b601b61b1c1ad49c3"
    binary=Path("cuts.exe" if sys.platform=="win32" else "cuts").resolve()
    subprocess.run([binary],input="\n".join(" ".join(map(str,r)) for r in rows).encode("ascii"),check=True)
    print("Six-root terms",len(data['hessian']),flush=True)
    num=0
    den=1
    mind=None
    with open("hosts.txt",encoding="ascii") as hosts,open("moments.bin","rb") as moments:
        for i,line in enumerate(hosts):
            h,a,b,c,old_b,old_s,aut=map(int,line.split())
            rec=moments.read(56)
            host,w_b,w_s=struct.unpack_from("<Qqq",rec)
            z_l=int.from_bytes(rec[24:40],"little",signed=True)
            z_s=int.from_bytes(rec[40:56],"little",signed=True)
            assert h==host and z_s>=0
            n=(T//35)*h.bit_count()+shifts[0]*a+shifts[1]*b+shifts[2]*c+wc*w_b-zc*z_l
            d=T+wc*w_s-zc*z_s
            assert d>0
            if mind is None or d<mind[0]:
                mind=(d,h)
            if n*den>num*d:
                num,den=n,d
                peak=[(h,w_b,w_s,z_l,z_s)]
            elif n*den==num*d:
                peak.append((h,w_b,w_s,z_l,z_s))
        assert i+1==1_295_600 and not moments.read(1)
    print("Minimum denominator",mind,"scale",T)
    print("Maximizers (mask, wb, ws, zlink, zsum)",peak)
    result=Fraction(num,den)
    print("Raw maximum",num,den)
    print("Exact maximum",result)
    print("Ceiling to 15 decimal places", -(-num*10**15//den),"/ 10^15")
    return result

if __name__=="__main__":
    verify(Path(sys.argv[1] if len(sys.argv)>1 else "../candidate.json"))
