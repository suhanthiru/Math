"""Independent exact coefficient and enumeration proof, no data from Rust
needed. Pass --compare after newexact.py to cross-check every raw score.
Run from this directory. Stdlib Python and a C++20 compiler.
"""
from pathlib import Path
from fractions import Fraction as R
import argparse, hashlib, json, struct, subprocess, sys, zlib
if not __debug__:raise RuntimeError("Assertions are required")
here=Path(__file__).resolve().parent
src=here.parents[1]/'correia'
binary=here/('permutation.exe' if sys.platform=='win32' else 'permutation')
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def integer(v):
    assert type(v) is int
    return v
def serialize(file,packet):
    prop=json.loads(file.read_bytes())
    assert all(integer(t)==0 for t in prop['shift']) and len(prop['shift'])==3
    assert not prop.get('cubic4')
    delta=file.with_suffix('.z')
    assert sha(delta)==prop['factors_sha256']
    print('Files',file.name,sha(file),sha(delta),flush=True)
    original=(src/'cert.bin').read_bytes()
    width=integer(prop.get('width',4))
    assert width in (4,8)
    with packet.open('wb') as f:
        f.write(struct.pack('<i',width))
        for off in range(0,40960,40):
            old,=struct.unpack_from('<q',original,off)
            f.write(struct.pack('<q',integer(prop['delta'][str(old)])))
        f.write(zlib.decompress(delta.read_bytes()))
        for group,n in [('hessian',6),('mixed4',68),('mixed2',18)]:
            f.write(struct.pack('<i',len(prop[group])))
            for j,z,m in prop[group]:
                assert integer(m)>=0 and len(z)==n
                f.write(struct.pack('<i%dq'%(n+1),integer(j),*map(integer,z),m))
def get_terms(groups,j,mask):
    vectors=[]
    # Reconcile different native record sizes with the S7 normalization.
    for f,size,w in groups:
        f.seek(j*size)
        assert int.from_bytes(f.read(8),'little')==mask
        row=f.read(size-8)
        assert len(row)==size-8
        for a,b,scale in w:
            vectors.append(scale*int.from_bytes(row[a:b],'little',signed=True))
    return vectors
def parse(file,rate,compare):
    groups=[]
    if compare:
        groups=[
          ((here/'rows.bin').open('rb'),56,[(0,16,1),(16,32,1),(32,48,1)]),
          ((src/'moments.bin').open('rb'),56,[(0,8,1),(8,16,1),(16,32,1),(32,48,1)]),
          ((here/'mixed.bin').open('rb'),72,[(0,16,2),(16,32,2),(32,48,2),(48,64,2)])]
    # Base denominators from the ordered slots, without the large common
    # scaling used in the other checker. Gram is 5 times an S7 sum.
    gram=5*5040*(5*10**10)**2
    degree=105*10**11
    test=5040*10**18
    from math import lcm
    scale=lcm(35,gram,degree,test)
    k0,k1,k2,k3=(scale//d for d in (35,gram,degree,test))
    print('Integer scale',scale,'output sha256',sha(file),flush=True)
    peak=None;bottom=None;count=0
    with file.open('rb') as t,(src/'hosts.txt').open(encoding='ascii') as hosts:
        for j,line in enumerate(hosts):
            if j%rate:continue
            count+=1
            h=int(line.split(' ',1)[0])
            out=t.read(184)
            assert len(out)==184 and int.from_bytes(out[:8],'little')==h
            terms=[int.from_bytes(out[i:i+16],'little',signed=True) for i in range(8,184,16)]
            if compare:
                want=get_terms(groups,j,h)
                assert terms==want,(j,h,terms,want)
            l1,l3,l5,wb,ws,z6,y6,z4,y4,z2,y2=terms
            n=k0*h.bit_count()+k1*(l1+l3+l5)+k2*wb-k3*(z6+z4+z2)
            d=scale+k2*ws-k3*(y6+y4+y2)
            assert d>0
            if bottom is None or d<bottom[0]:bottom=d,h
            if peak is None or n*peak[1]>peak[0]*d:
                peak=n,d,[h]
            elif n*peak[1]==peak[0]*d:peak[2].append(h)
        assert not t.read(1) and j==1295599
    for f,_,_ in groups:f.close()
    n,d,masks=peak
    print('Hosts',count,'compared with Rust',compare,flush=True)
    print('Minimum denominator',bottom,'scale',scale)
    print('Peak',len(masks),masks[:6])
    print('Maximum',R(n,d),'ceiling at scale 10^15',-(-n*10**15//d))
    if rate!=1:print('This was a sample only')
    return R(n,d)
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('file',type=Path)
    ap.add_argument('--threads',type=int,default=3)
    ap.add_argument('--rate',type=int,default=1)
    ap.add_argument('--compare',action='store_true')
    args=ap.parse_args()
    assert sha(src/'hosts.txt')=='feb59aadc7ff8fced3634beeebd05645f92ffd01f8427f2b601b61b1c1ad49c3'
    assert sha(src/'cert.bin')=='0ff0295da1296d8c00cf8a8f3ca0912c6a2412070ea865a375e7ff03e2f08029'
    packet=here/'input-S7.bin'
    output=here/'scores-S7.bin'
    serialize(args.file,packet)
    subprocess.run([binary,src/'cert.bin',src/'hosts.txt',packet,output,str(args.threads),str(args.rate)],check=True)
    parse(output,args.rate,args.compare)
if __name__=='__main__':run()
