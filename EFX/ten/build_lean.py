"""Build the Lean 4.8.0 replayer from source. Only the Lean distribution is used."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

def main():
    base = Path(__file__).resolve().parent
    scratch = base/'local'
    scratch.mkdir(exist_ok=True)
    p = argparse.ArgumentParser()
    p.add_argument('--bin',type=Path,help='Directory containing lean and leanc')
    p.add_argument('--output',type=Path,default=scratch/'replay.exe')
    p.add_argument('--bottom-output',type=Path,default=scratch/'bottom.exe')
    args = p.parse_args()
    bindir = args.bin
    if bindir is None:
        local = scratch/'lean-4.8.0-windows'/'bin'
        if (local/'lean.exe').is_file():
            bindir = local
        elif shutil.which('lean'):
            bindir = Path(shutil.which('lean')).absolute().parent
        else:
            sys.exit('Lean 4.8.0 was not found. Supply --bin PATH.')
    bindir=bindir.absolute()
    exe = '.exe' if os.name=='nt' else ''
    lean = str(bindir/('lean'+exe))
    leanc = str(bindir/('leanc'+exe))
    tmp = scratch/'build'
    tmp.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(tmp), TMPDIR=str(tmp), TEMP=str(tmp), TMP=str(tmp))
    def run(cmd):
        print(' '.join(map(str,cmd)),flush=True)
        r=subprocess.run(cmd,cwd=base,env=env,text=True,encoding='utf-8',errors='replace',
                         stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
        print(r.stdout,end='',flush=True)
        if r.returncode or 'sorryAx' in r.stdout or "uses 'sorry'" in r.stdout:
            raise SystemExit('Build failed or an unfinished proof was detected')
        return r.stdout
    if 'version 4.8.0,' not in run([lean,'--version']):
        print('Warning: only Lean 4.8.0 has been tested.', file=sys.stderr)
    def compile_module(mod):
        source=tmp/(mod+'.c')
        target=tmp/(mod+'.o')
        run([lean,'-o',tmp/(mod+'.olean'),'-c',source,mod+'.lean'])
        run([leanc,'-O2','-c',source,'-o',target])
        return target
    objects=[compile_module(mod) for mod in ('Kernel','Semantics','Interpretation','Document')]
    chain=['Pattern','Perturb','Progress','Masks','Exchange','Bits','Source','Bijection','Packing',
           'Rescore','Transport','First','Top','Match','Assemble','Layout','Vectors','Geometry',
           'Realize','Census','Solution','Replay']
    proof=[compile_module(mod) for mod in chain]
    run([leanc,'-O2',*objects,*proof,'-o',args.output.absolute()])
    block=[compile_module(mod) for mod in ('Bottom','BottomReplay')]
    run([leanc,'-O2',*objects,*block,'-o',args.bottom_output.absolute()])
    for mod in ('Dyadic','Restrict','Seven','Wider','Four','Prices','Cross','Fixed'):
        run([lean,'-o',tmp/(mod+'.olean'),mod+'.lean'])
    groups=set()
    for mode,n in [([],87),(['--direct'],173),(['--early'],15)]:
        names=subprocess.check_output([args.output.absolute(),*mode,'--list'],text=True,env=env,cwd=base).splitlines()
        if len(names)!=n or len(set(names))!=n or groups.intersection(names):
            raise ValueError('wrong inventory')
        groups.update(names)
    run([args.output.absolute(),'--test-coverage'])
    print('Built both replayers, checked additional lemmas, and generated 275 distinct cases.')

if __name__=='__main__':
    main()
