"""Generate, archive and independently check marked core records.

Use --make to generate and compress the data, --archive for existing raw
.work/K_N.mark files. With neither option only compressed inputs are needed.
"""
from pathlib import Path
import argparse,gzip,shutil,subprocess,os
from sparse_run import command
import cover

def run(k,n,make,archive,mode='marked',fast=False):
    stem=f'{k}_{n}'
    G,X,_,_=cover.paths(n,k)
    ext={'marked':'mark','balanced':'bal','three':'three'}[mode]
    M=Path(f'.work/{stem}.{ext}');Z=Path(f'cert/{mode}/{stem}.{ext}.gz')
    if fast:
        if mode!='balanced':raise ValueError('--fast requires --mode balanced')
        M=Path(f'.work/{stem}.fast')
    if make:
        subprocess.run(command('fastbal' if fast else mode,n,k,G,X,M),check=True)
    if make or archive:
        Z.parent.mkdir(parents=True,exist_ok=True)
        with M.open('rb') as f,Z.open('wb') as raw,gzip.GzipFile(
                filename='',mode='wb',compresslevel=4,mtime=0,fileobj=raw) as dest:
            shutil.copyfileobj(f,dest,2**20)
    with gzip.open(Z,'rb') as src,subprocess.Popen(command(
            'check_'+mode,n,k,G,X,'-'),stdin=subprocess.PIPE) as p:
        try:
            with p.stdin as out:shutil.copyfileobj(src,out,2**20)
        except BrokenPipeError:pass
        if p.wait():raise ValueError(('failed',k,n))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('k',nargs='+',type=int)
    a.add_argument('--n',nargs='+',type=int)
    a.add_argument('--archive',action='store_true')
    a.add_argument('--make',action='store_true')
    a.add_argument('--fast',action='store_true',help='phase I objective for the balanced mark test')
    a.add_argument('--mode',choices=['marked','balanced','three'],default='marked')
    b=a.parse_args()
    for k in b.k:
        for n in b.n or range(k+3,2*k+1):run(k,n,b.make,b.archive,b.mode,b.fast)
