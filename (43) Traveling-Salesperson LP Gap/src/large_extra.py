"""Account for every exception to the large quartic color test.

First replay batches.py. Its check_color run creates the ordered files of
remaining graph6 lines, indexed in each batch. This module compares the
entire stream to the additional witnesses, including the empty case.
A second-factor solver is optional at discovery. The expensive search is
unnecessary for replay. The checkers need no Python dependencies.
"""
import argparse,hashlib,os,sys,subprocess,shutil,gzip,json,tempfile,time
from pathlib import Path
from collections import Counter
from batches import root,large,cert,name,require
from center_aux import generate,read
from check_local import verify

def run(n,i,parts,make,jobs):
    tag=name(n,i,parts)
    info=json.loads((cert/(tag+'.json')).read_text())
    extra=large/(tag+'.extra')
    raw=extra.read_bytes()
    require(hashlib.sha256(raw).hexdigest()==info['sha256_extra'],tag,'exception checksum')
    lines=raw.splitlines()
    require(len(lines)==info['extra'],tag,'missing exception')
    if not lines:
        print('NO_EXCEPTIONS',tag,flush=True)
        return Counter()
    first=cert/(tag+'.factors.gz')
    second=cert/(tag+'.tables.gz')
    with tempfile.TemporaryDirectory(prefix='rep_',dir=root) as folder:
        T=Path(folder).resolve()
        require(T.parent==root and T.name.startswith('rep_'))
        G=T/'input.g6';X=T/'factors.txt';B=T/'rest.txt'
        last=-1
        with G.open('wb') as f:
            for s in lines:
                idx,g=s.split()
                require(last<int(idx)<info['graphs'],tag,'graph index')
                last=int(idx)
                f.write(g+b'\n')
        if make:
            subprocess.run([root/('center.exe' if os.name=='nt' else 'center'),str(n),G,X],check=True)
            with first.open('wb') as out,gzip.GzipFile(filename='',mode='wb',fileobj=out,mtime=0) as dest:
                dest.write(X.read_bytes())
        with gzip.open(first,'rb') as f:X.write_bytes(f.read())
        subprocess.run([root/('check_center.exe' if os.name=='nt' else 'check_center'),
                        str(n),G,X,B],check=True)
        if make:generate(second,n,B,jobs)
        stat=Counter()
        with gzip.open(second,'rt') as f:
            for j,E,_ in read(B,n):
                key,perms,rows=json.loads(next(f))
                require(key==j)
                z,W=verify(n,E,(perms,rows),True,check_graph=False)
                stat.update(z)
            require(not f.read(1))
        out=Counter(extra=len(lines),factors=len(lines)-stat['graphs'],tables=stat['graphs'])
        print('REPAIRED',tag,dict(out),dict(stat),flush=True)
        return out

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('n',type=int)
    arg.add_argument('--indices',type=int,nargs='+')
    arg.add_argument('--parts',type=int,default=1)
    arg.add_argument('--make',action='store_true')
    arg.add_argument('-j',type=int,default=1)
    a=arg.parse_args()
    total=Counter()
    for t in a.indices or range(a.parts):
        require(0<=t<a.parts)
        total.update(run(a.n,t,a.parts,a.make,a.j))
    if a.indices is None:
        z=json.loads((cert/f'quartic{a.n}.json').read_text())
        require(z['parts']==a.parts and z['extra']==total['extra'])
        print('ALL_REPAIRED',a.n,dict(total),flush=True)
