"""Stream sparse certificates to or from disk, with optional full replay.

--graphs generates the two lists with nauty's geng and saves the extras.
--vertices runs exact double description on the main list.
--pack runs pricing. --archive compresses a freshly generated pack file.
--replay compares a second exact vertex run to the saved vertex stream.
--universes checks the supports by labelled counts and counts weighted orbits.
The independent integer walk and vertex checker runs on the archive by default.
"""
from pathlib import Path
import argparse,os,shutil,subprocess,gzip,filecmp,re,sys
import cover

def exe(s):
    return '.work/'+s+('.exe' if os.name=='nt' else '')
def command(name,*args):
    return [exe(name)]+[str(t) for t in args]
def run(name,*args):
    subprocess.run(command(name,*args),check=True)

def verify(n,k,G,F,archive,strong=False):
    cmd=command('check_pack',n,k,G,F,'-')
    with gzip.open(archive,'rb') as src,subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        try:
            with p.stdin as dst:shutil.copyfileobj(src,dst,1024**2)
        except BrokenPipeError:pass
        msg=p.stdout.read().decode('ascii')
        if p.wait():raise RuntimeError(('certificate error',archive,p.returncode))
        print(msg,end='',flush=True)
        if strong and k>=4:
            match=re.search(rf'^NO_THREE n={n} k={k} load=(\d+)/(\d+) ',msg,re.M)
            if not match:raise ValueError(('missing NO_THREE',archive))
            a,b=map(int,match.groups())
            if b<=0 or a*(3*k-7)>b*(4*k-10):raise ValueError(('sharp bound',archive,a,b))

def process(n,k,o):
    stem=f'{k}_{n}'
    G,F,_,A=cover.paths(n,k)
    W=Path(f'.work/{stem}.pack')
    arc=Path(f'cert/sparse/{stem}.pack.gz')
    if o.graphs:
        if G.parent.name=='augmented':raise ValueError('use aug_support.py to regenerate the augmented input order')
        run('geng','-Cd3',n,n+k,G)
        run('geng','-d3',n,n+k,A)
    if o.vertices:
        run('dd',n,k,G,F)
    if o.replay:
        R=Path(f'.work/replay_{stem}.txt')
        run('dd',n,k,G,R)
        if not filecmp.cmp(F,R,shallow=False):raise ValueError(('replay',n,k))
    if o.universes or o.graphs or o.split:
        cover.row(n,k,exe('cover'),o.graphs or o.split)
    if o.pack:
        run('pack',n,k,G,F,W,*(o.target or []))
    if o.archive or o.pack:
        with W.open('rb') as src,arc.open('wb') as raw,gzip.GzipFile(
                filename='',mode='wb',compresslevel=5,mtime=0,fileobj=raw) as dst:
            shutil.copyfileobj(src,dst,1024**2)
    verify(n,k,G,F,arc,o.strong)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('k',nargs='+',type=int)
    p.add_argument('--n',nargs='+',type=int)
    p.add_argument('--target',nargs=2,type=int,metavar=('NUM','DEN'),
                   help='try a stronger bound off three-unit cuts')
    for flag in ('graphs','vertices','replay','pack','archive','universes','split','strong'):
        p.add_argument('--'+flag,action='store_true')
    o=p.parse_args()
    for folder in ['.work','data/supports','data/cores','cert/sparse']:
        Path(folder).mkdir(parents=True,exist_ok=True)
    for k in o.k:
        for n in (o.n or range(k+3,2*k+1)):process(n,k,o)
