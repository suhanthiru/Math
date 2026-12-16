"""Exhaustive integer evaluation with independently regenerated host data.
Build ../../correia/cuts.rs and mixed.rs with overflow checking turned on.
All scratch files stay in the current project. No third-party modules.
"""
import hashlib
import json
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
src=here.parents[1]/"correia"
D=63*10**18
C=10**11
F=10**12
T=D*F**2
wc=T//(105*C)
zc=T//(5040*1000**2*F)
assert wc*105*C==zc*5040*1000**2*F==T
def digest(f):
    with f.open('rb') as fp:
        return hashlib.file_digest(fp,'sha256').hexdigest()
def test(rows,k):
    n={6:6,4:68,2:18}[k]
    block=[[len(rows)]]
    for j,z,q in rows:
        assert len(z)==n and all(type(a) is int for a in [j,*z,q])
        assert 0<=j<={6:2**20-1,4:3,2:0}[k] and q>=0
        block.append([j,*z,q])
    return block
def inputs(file):
    print("SHA-256",file,digest(file),flush=True)
    data=json.loads(file.read_bytes())
    assert len(data['shift'])==3
    assert all(type(v) is int for v in data['shift']+list(data['delta'].values()))
    shifts=[(F+x)**2 for x in data['shift']]
    assert digest(src/'cert.bin')=="0ff0295da1296d8c00cf8a8f3ca0912c6a2412070ea865a375e7ff03e2f08029"
    assert digest(src/'hosts.txt')=="feb59aadc7ff8fced3634beeebd05645f92ffd01f8427f2b601b61b1c1ad49c3"
    orig=struct.unpack_from('<5120q',(src/'cert.bin').read_bytes())
    weights=[w+data['delta'][str(w)] for w in orig]
    six=test(data['hessian'],6)
    four=test(data['mixed4'],4)
    two=test(data['mixed2'],2)
    print("Directions for six, four and two roots",len(six)-1,len(four)-1,len(two)-1,flush=True)
    def raw(rows):
        return "\n".join(" ".join(map(str,r)) for r in rows).encode("ascii")
    return shifts,raw([weights]+six),raw(four+two)
def moments(sh,alt=None):
    with (src/'hosts.txt').open(encoding='ascii') as hosts,(src/'moments.bin').open('rb') as a,(here/'mixed.bin').open('rb') as b:
        for i,line in enumerate(hosts):
            h,l1,l3,l5,b0,s0,aut=map(int,line.split())
            ra=a.read(56)
            rb=b.read(72)
            h1,wb,ws=struct.unpack_from('<Qqq',ra)
            h2,=struct.unpack_from('<Q',rb)
            assert h==h1==h2 and len(ra)==56 and len(rb)==72
            z6,y6=[int.from_bytes(ra[j:j+16],'little',signed=True) for j in (24,40)]
            z4,y4,z2,y2=[int.from_bytes(rb[j:j+16],'little',signed=True) for j in (8,24,40,56)]
            assert y6>=0
            gram=sh[0]*l1+sh[1]*l3+sh[2]*l5 if alt is None else alt(i,h)
            n=T//35*h.bit_count()+gram+wc*wb-zc*(z6+2*(z4+z2))
            d=T+wc*ws-zc*(y6+2*(y4+y2))
            yield h,n,d,(wb,ws,z6,y6,z4,y4,z2,y2)
        assert i+1==1295600 and not a.read(1) and not b.read(1)
def maximum(sh,alt=None,ref=Fraction(5573,10000)):
    num,den=0,1
    mind=None
    top=[]
    over=0
    for h,n,d,info in moments(sh,alt):
        assert d>0
        if mind is None or d<mind[0]:mind=d,h
        if n*den>num*d:
            num,den=n,d
            peak=[(h,*info)]
        elif n*den==num*d:peak.append((h,*info))
        if n*ref.denominator>d*ref.numerator:
            over+=1
            if n*ref.denominator*10**6>d*(ref.numerator*10**6+5*ref.denominator):top.append(h)
    print("Above",ref,over,"by >5e-6",len(top),top[:10])
    print("Minimum denominator",mind,"scale",T)
    print("Maximizers (mask, wb, ws, z6, y6, z4, y4, z2, y2)",peak[:15],"count",len(peak))
    print("Raw maximum",num,den)
    print("Exact maximum",Fraction(num,den))
    print("Ceiling to 15 decimal places", -(-num*10**15//den),"/ 10^15")
    return Fraction(num,den)
def submit(file):
    sh,si,mi=inputs(file)
    ext='.exe' if sys.platform=='win32' else ''
    old=subprocess.Popen([src/('cuts'+ext)],stdin=subprocess.PIPE,cwd=src)
    try:
        with subprocess.Popen([here/('mixed'+ext),src/'hosts.txt',here/'mixed.bin'],stdin=subprocess.PIPE,cwd=here) as new:
            new.stdin.write(mi)
            new.stdin.close()
            old.communicate(si)
            assert old.returncode==0 and new.wait()==0
    finally:
        old.wait()
    print("Raw moment digests",digest(src/'moments.bin'),digest(here/'mixed.bin'),flush=True)
    return sh
if __name__=='__main__':
    maximum(submit(Path(sys.argv[1])))
