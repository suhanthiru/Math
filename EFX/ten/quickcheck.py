"""Feed the independently encoded Rust verifier one compact object per line.

Run "python -I -S quickcheck.py --build" with a recent rustc on PATH.
No packages are downloaded. The Rust executable itself verifies every
step and checks coverage. Python supplies only the gzip transport.
"""
from pathlib import Path
import argparse,gzip,os,shutil,subprocess,time,json

BASE=Path(__file__).resolve().parent

def run(args):
    scratch=BASE/'local'
    scratch.mkdir(exist_ok=True)
    exe=(args.exe or scratch/'audit.exe').resolve()
    if args.build:
        env=dict(os.environ,TMP=str(scratch),TEMP=str(scratch),TMPDIR=str(scratch))
        subprocess.run(['rustc','--version'],env=env,check=True,cwd=BASE)
        subprocess.run(['rustc','--edition','2021','-O','-C','overflow-checks=yes',
                        'audit.rs','-o',str(exe)],check=True,env=env,cwd=BASE)
    started=time.perf_counter()
    command=[str(exe)]
    if args.one:
        paths=[args.one]
        command+=['--one']
    else:
        paths=[path for folder in ('preliminary','direct','certified')
               for path in sorted((BASE/folder).glob('*.json.gz'))]
    with subprocess.Popen(command,stdin=subprocess.PIPE,cwd=scratch) as proc:
        try:
            for f in paths:
                with gzip.open(f,'rb') as source:
                    shutil.copyfileobj(source,proc.stdin,length=1024**2)
                proc.stdin.write(b'\n')
        finally:
            proc.stdin.close()
        if proc.wait()!=0:
            raise SystemExit('Rust verification failed')
    print('Elapsed %.2f s'%(time.perf_counter()-started),flush=True)

def controls(exe):
    src=min((BASE/'certified').glob('*.json.gz'),key=lambda f:f.stat().st_size)
    data=json.loads(gzip.decompress(src.read_bytes()))
    def accept(doc,single=True,duplicate=False):
        raw=json.dumps(doc,separators=(',',':')).encode('ascii')+b'\n'
        if duplicate:raw+=raw
        return subprocess.run([str(exe.resolve())]+(['--one'] if single else []),input=raw,
                              cwd=BASE/'local',capture_output=True).returncode==0
    if not accept(data):raise ValueError('Valid control failed')
    if accept(data,False) or accept(data,False,True):raise ValueError('Bad inventory')
    lines=data['lines']
    nbad=0
    def reject(doc):
        nonlocal nbad
        if accept(doc):raise ValueError('Accepted a malformed proof')
        nbad+=1
    reject({**data,'case':'T0000s012x'})
    reject({**data,'order':12})
    reject({**data,'rule':3})
    reject({**data,'lines':lines[:-1]})
    reject({**data,'lines':lines[:-1]+[['R',[],[]]]})
    reject({**data,'lines':lines[:-1]+[['R',[],[len(lines)]]]})
    # The rest of the argument remains intact. The inserted record
    # must be checked even when nothing needs it for the final step.
    tail=[['R',r[1],[k+1 for k in r[2]]] if r[0]=='R' else r for r in lines]
    for rec in [['F',[42]],['M','0011223332',25],['M','4444444444',2],
                ['A',[1050625]],['A',[1050625],[0]],['A',[2]],['R',[],[2]]]:
        reject({**data,'lines':[rec]+tail})
    print('Rejected',nbad,'bad arguments, an incomplete inventory and a duplicate.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',action='store_true')
    p.add_argument('--exe',type=Path)
    p.add_argument('--one',type=Path,help='Single proof file only, no coverage claim')
    p.add_argument('--controls',action='store_true')
    a=p.parse_args()
    run(a)
    if a.controls:controls(a.exe or BASE/'local'/'audit.exe')
