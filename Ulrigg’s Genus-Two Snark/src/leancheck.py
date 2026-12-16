"""Recheck the finite Lean theorems with stock Lean 4.24.0, no Mathlib or Lake."""
import os
from pathlib import Path
import sys,subprocess,argparse
from maps import ROOT,OUT,check

HERE=ROOT/'lean'
def run(lean,mod,compile,cap,env):
    args=[lean,'-j','1','-s','65536']
    if compile:
        args+=['-o','lean/'+mod+'.olean']
    args+=['lean/'+mod+'.lean']
    print(' '.join(args),flush=True)
    log=OUT/('Lean-'+mod+'.log')
    with log.open('wb') as f:
        p=subprocess.Popen(args,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
        if cap and os.name=='nt':
            # Optional memory bound only for our own child process.
            import ctypes as C
            counters=(C.c_size_t*12)()
            try:
                while True:
                    try:
                        p.wait(timeout=1)
                        break
                    except subprocess.TimeoutExpired:pass
                    if C.windll.psapi.GetProcessMemoryInfo(C.c_void_p(int(p._handle)),C.byref(counters),C.sizeof(counters)):
                        if counters[2]>cap*1024**2:
                            raise MemoryError(f'{mod} exceeded optional RAM cap of {cap} MiB')
            finally:
                if p.poll() is None:
                    p.terminate()
                    p.wait()
        ret=p.wait()
    s=log.read_text(encoding='utf8')
    print(s if not ret else s[-2000:],flush=True)
    check(ret==0 and 'sorryAx' not in s and 'declaration uses' not in s)

def main():
    if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(errors='backslashreplace')
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--memory-mib',type=int,default=0,help='Optional working-set limit on 64-bit Windows')
    parser.add_argument('--regenerate',action='store_true')
    parser.add_argument('modules',nargs='*')
    a=parser.parse_args()
    OUT.mkdir(exist_ok=True)
    if a.regenerate:
        for s in ['lean_data','lean_transfer','lean_cuts','lean_wheels']:
            subprocess.run([sys.executable,'src/'+s+'.py'],check=True,cwd=ROOT)
    ver=subprocess.check_output([a.lean,'--version']).decode().strip()
    print(ver,flush=True)
    check('4.24.0' in ver)
    env=os.environ.copy()
    env['LEAN_PATH']=str(HERE)
    for mod in a.modules or ['MapCheck','Palette','Transfer','Witness','Join','TransferData','Annulus','Height','Pentagon','Opening','Covers','Disk','Wheels']:
        run(a.lean,mod,mod in ('MapCheck','Palette','Transfer','Witness'),a.memory_mib,env)

if __name__=='__main__':main()
