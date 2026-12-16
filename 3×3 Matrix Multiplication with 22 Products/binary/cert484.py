"""Class 484, over F2. Pack or independently audit the search's coverage log.
Full replay uses fresh executables and creates about 110 MB of temporary data
inside the project. No unchecked timeouts are accepted.
"""
import argparse,hashlib,os,json,struct,sys,subprocess,tempfile
from pathlib import Path
from control import verify
ROOT=Path(__file__).resolve().parent
HERE=ROOT/'certificate484'
def table_hash():
    b=(ROOT/'classes.tsv').read_bytes().replace(b'\r\n',b'\n')
    return hashlib.sha256(b).hexdigest()
def read(p):
    return Path(p).read_text(encoding='utf-8-sig').strip().splitlines()
def norm(l):
    return ' '.join(l.split())
def dump(dst,ls):
    dst.write_text(''.join(t+'\n' for t in ls),encoding='ascii',newline='\n')
def rows(lines,k):
    result=[]
    for i,l in enumerate(lines):
        z=l.split()
        assert len(z)==k and len(z[-1])==16
        result.append([*map(int,z[:-1]),int(z[-1],16)])
    return sorted(result)
def madebin(directory,n):
    # Preserve deterministic input order for the second pass.
    hard=sorted(tuple(map(int,l.split())) for l in read(directory/'pass1.open'))
    with (directory/'profiles.bin').open('rb') as f:
        assert f.seek(0,os.SEEK_END)==8*n
        h=-1
        for i,m,d in hard:
            assert h<i<n and 0<=d<=20
            f.seek(8*i)
            assert struct.unpack('<Q',f.read(8))[0]==m
            h=i
    (directory/'hard.bin').write_bytes(b''.join(struct.pack('<Q',v)for i,v,d in hard))
    return hard
def pack(directory):
    enum=read(directory/'enumerated.log')
    assert len(enum)==252
    files={'enum.txt':[' '.join(t.split()[:7]) for t in enum[2:-1]]}
    n=int(enum[-1].split()[1])
    hard=madebin(directory,n)
    files['deferred.txt']=[' '.join(map(str,l)) for l in hard]
    for j in (1,2):
        assert not read(directory/f'pass{j}.sat')
        if j==2:assert not read(directory/'pass2.open')
        files[f'pass{j}.txt']=sorted(map(norm,read(directory/f'pass{j}.log')),key=lambda s:int(s.split()[0]))
    return files
def audit(files):
    enum=rows(files['enum.txt'],7)
    assert [r[0] for r in enum]==list(range(249))
    assert len({r[1] for r in enum})==249
    assert all(3<=r[1].bit_count()<=16 and r[4]<=r[3] and r[4]<=r[5]<=576*r[4] for r in enum)
    n=sum(t[4] for t in enum)
    print('total',n,'oriented profiles',sum(t[5] for t in enum),'slice survivors',sum(t[3] for t in enum))
    hard=[tuple(map(int,l.split()))for l in files['deferred.txt']]
    assert hard==sorted(hard) and len(set(i for i,m,d in hard))==len(hard)
    assert all(0<=i<n and m.bit_count()==20 and m<1<<46 and d<20 for i,m,d in hard)
    total=0
    for k,stride,n1 in [(1,8192,n),(2,4,len(hard))]:
        r=rows(files[f'pass{k}.txt'],8)
        assert len(r)==(n1+stride-1)//stride
        for j,(ix,l,h,nodes,depth,op,sat,digest) in enumerate(r):
            assert (ix,l,h)==(j,j*stride,min(n1,(j+1)*stride))
            assert nodes>=h-l and depth<20 and sat==0
            assert op==(sum(l<=i<h for i,m,d in hard) if k==1 else 0)
        print('pass',k,'profiles',n1,'nodes',sum(t[3]for t in r),'max depth',max(t[4] for t in r),'deferred',sum(t[5]for t in r))
        total+=sum(t[3]for t in r)-sum(t[5] for t in r)*(1024+1)
    print('completed trees, nodes',total,'T_484 rank 21 conditional on the cited binary bounds and replay')
    return n
def replay(work,workers):
    def build(name,src=None,test=False):
        exe=work/(name+('.exe' if os.name=='nt' else ''))
        args=['rustc','--edition','2021','-O','-C','target-cpu=native']
        if test:args+=['--test']
        subprocess.run(args+[str(ROOT/((src or name)+'.rs')),'-o',str(exe)],cwd=work,check=True)
        return str(exe)
    def go(cmd,log=None):
        if log:
            with (work/log).open('wb') as f:subprocess.run(cmd,cwd=work,stdout=f,check=True)
        else:subprocess.run(cmd,cwd=work,check=True)
    go([build('controls','run484',True)])
    go([build('enumerate'),'0','249','profiles.bin'],'enumerated.log')
    n=int(read(work/'enumerated.log')[-1].split()[-1])
    prog=build('run484')
    go([prog,'profiles.bin','pass1',str(workers),'1024','8192'])
    madebin(work,n)
    go([prog,'hard.bin','pass2',str(workers),'10000000','4'])
    return pack(work)
def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('--collect',action='store_true')
    p.add_argument('--replay',action='store_true')
    p.add_argument('--workers',type=int,default=4)
    a=p.parse_args();assert 1<=a.workers<=16
    os.chdir(ROOT)
    verify(484)
    assert table_hash()=='ca3a67d2d2a8def81a10733c29ca5e59e1ca0923159f574901cb55c49880b054'
    if a.collect:
        v=pack(ROOT)
        audit(v)
        HERE.mkdir(exist_ok=True)
        for k,f in v.items():dump(HERE/k,f)
    src={k:read(HERE/k)for k in ['enum.txt','deferred.txt','pass1.txt','pass2.txt']}
    if not a.collect:audit(src)
    if a.replay:
        with tempfile.TemporaryDirectory(prefix='recheck484_',dir=ROOT)as w:
            fresh=replay(Path(w),a.workers)
            audit(fresh)
            assert fresh==src
        print('Replayed every batch. Counts and branch digests match.')
    else:print('Coverage audit only. Run with --replay for the proof search.')
if __name__=='__main__':main()


