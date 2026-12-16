"""Derive a short independent candidate from Tomar's public v3 proof.

Input release under CC BY 4.0 by T. S. Tomar, DOI 10.5281/zenodo.24093810.
Only this discovery stage uses the large rational entries. We replace
them by approximate dyadics. The checker proves a bound from those
dyadics alone and needs no assumption about how close these are.
"""
from pathlib import Path
import tarfile,hashlib,gzip,sys,zipfile,time,re,shutil,os
BASE=Path(__file__).resolve().parent
ARCHIVE=BASE.parent/'universal'/'proof_5_43.tgz'
SHA='abe0c8f9e432766e64a853d9bd23c68590501531e0ab81897ae85aa7b16c57dd'
def dyad(v,bits):
    neg=v.startswith(b'-')
    if neg:v=v[1:]
    if b'//' in v:p,q=v.split(b'//')
    else:p,q=v,b'1'
    if p==b'0':return b'0'
    digs=35+bits//3
    a,b=p[:digs],q[:digs]
    ex=len(p)-len(a)-len(q)+len(b)
    top=int(a)*10**max(ex,0)
    den=int(b)*10**max(-ex,0)
    n=((top<<bits)+(den>>1))//den
    return str(-n if neg else n).encode()
def recode(f,g,bits):
    line=f.readline()
    n,d=map(int,line.split())
    g.write(line)
    for i in range(n):
        data=f.readline().split()
        if len(data)!=d:raise ValueError((i,n,d,len(data)))
        g.write(b' '.join(dyad(v,bits) for v in data)+b'\n')
    if f.read().strip():raise ValueError('trailing data')
    return n,d
def derive(path,out,bits=256):
    tm=time.monotonic()
    with open(path,'rb') as h:
        dig=hashlib.sha256()
        while data:=h.read(2**20):dig.update(data)
        if dig.hexdigest()!=SHA:raise ValueError('complete proof SHA')
    print('Verified reference SHA-256',SHA,'precision',bits,flush=True)
    def fileinfo(name):
        z=zipfile.ZipInfo(name)
        z.compress_type=zipfile.ZIP_DEFLATED
        z.external_attr=0o600<<16
        return z
    seen=set()
    with gzip.open(path,'rb') as inp,tarfile.open(fileobj=inp,mode='r|',bufsize=2**18) as tar,zipfile.ZipFile(out,'w') as z:
        z.writestr(fileinfo('rounding.txt'),str(bits)+'\n')
        z.writestr(fileinfo('credit.txt'),'T. S. Tomar (2026), proof_5_43.tgz, version 3.\n'
                    'https://doi.org/10.5281/zenodo.24093810\n'
                    'Creative Commons Attribution 4.0 International\nhttps://creativecommons.org/licenses/by/4.0/\n'
                    'Changes: the dense matrices are replaced with new finite-precision dyadics.\n')
        for m in tar:
            if m.isdir():continue
            if not m.isfile() or not re.fullmatch(r'proofs/5_43/[A-Za-z0-9_]+\.txt',m.name):raise ValueError(m.name)
            name=m.name.rsplit('/',1)[1]
            if name in seen:raise ValueError('duplicate '+name)
            seen.add(name)
            f=tar.extractfile(m)
            with z.open(fileinfo(name),'w') as g:
                if name.startswith('dense_'):
                    n,d=recode(f,g,bits)
                    desc=(n,d)
                else:
                    h=f.readline()
                    desc=h[:80].decode().strip()
                    g.write(h)
                    shutil.copyfileobj(f,g,1024*512)
            print(name,m.size,desc,z.getinfo(name).file_size,round(time.monotonic()-tm,1),flush=True)
        while inp.read(2**20):pass
    print('DONE',len(seen),'files',os.path.getsize(out),'bytes',flush=True)
if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else ARCHIVE
    b=int(sys.argv[2]) if len(sys.argv)>2 else 256
    derive(path,BASE/'certificates'/('tomar%d.zip'%b),b)
