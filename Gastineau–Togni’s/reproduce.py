"""Reproduction driver. Default mode checks the supplied files with Python.

Full regeneration is intended for a fresh copy of the distribution.
"""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

BASE=Path(__file__).resolve().parent
os.chdir(BASE)
CACHE=BASE/'.cache'
CACHE.mkdir(exist_ok=True)
LOCALBIN=CACHE/'lean-4.24.0-windows'/'bin'
if (LOCALBIN/'lake.exe').is_file():
    os.environ['PATH']=str(LOCALBIN)+os.pathsep+os.environ['PATH']

def run(*args,cwd=BASE):
    strings=list(map(str,args))
    print('+',shlex.join(strings),flush=True)
    subprocess.run(strings,cwd=cwd,check=True)

def rust(name,*args):
    exe=CACHE/(name+('.exe' if os.name=='nt' else ''))
    run('rustc','--edition','2021','-C','opt-level=3','-C','overflow-checks=yes',f'src/{name}.rs','-o',exe)
    run(exe,*args)

def py(name,*args):
    run(sys.executable,f'src/{name}.py',*args)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--regenerate',action='store_true',help='Rebuild catalogs, solver proofs, dense table and witnesses')
    ap.add_argument('--mass',action='store_true',help='Also run the independent BLISS/VF2 check of cubic inputs')
    ap.add_argument('--stress',action='store_true',help='Run the minimum-deletion stress tests')
    ap.add_argument('--root-limit',type=int,choices=range(5,20,2),default=17,
                    help='Largest side order used for rooted conversions with --stress')
    ap.add_argument('--switches',action='store_true',help='Recreate sample colorings, test switches and try planted graphs')
    ap.add_argument('--lean',action='store_true',help='Build the Lean 4.24 kernel proofs')
    ap.add_argument('--replay',action='store_true',help='Build Lean proofs and replay the compiled declarations over Std')
    ap.add_argument('--mathlib',type=Path,metavar='DIR',help='Build Lean proofs and check the optional interface using a built Mathlib v4.24.0 tree')
    ap.add_argument('--pdf',action='store_true',help='Build both papers with the local pdflatex')
    ap.add_argument('--quick',action='store_true',help='Skip all census checks')
    args=ap.parse_args()
    if not __debug__:
        raise RuntimeError('assertions required')
    if args.regenerate:
        if not args.quick:
            rust('cubic',18)
            rust('optimal')
            rust('bridge',19)
            rust('census24')
        py('exact','--test')
        py('ratio','--write')
        py('pairs')
        rust('full_pairs')
        py('make_local')
        py('tables')
        py('export_lean')
        py('export_all')
        py('export_gaps')
    py('dense')
    py('anchors')
    py('audit_local')
    py('read_tables')
    py('gaps')
    py('export_gaps','--check')
    py('check_unsat')
    py('sharp')
    if args.regenerate or not args.quick:
        py('cut_examples',*(['--write'] if args.regenerate else []))
    py('verify_cut_examples')
    py('verify_ratio')
    if not args.stress:
        py('fourrank')
    py('test_boundary',*(['--full','--limit',14] if args.stress else []))
    py('test_joint',*(['--full'] if args.stress else []))
    py('test_fixed',*(['--full'] if args.stress else []))
    py('test_rooted',*(['--full','--limit',args.root_limit] if args.stress else []))
    if args.quick:
        py('extremal')
    else:
        py('extremal','--regenerate' if args.regenerate else '--compare')
    py('test_bridge_roots',*(['--full'] if args.stress else []),
       *(['--regenerate'] if args.regenerate else []))
    if args.switches:
        py('switches')
        py('planted',600)
    if args.regenerate:
        py('test_construct',*([] if args.quick else ['--catalog']))
    elif args.quick:
        py('test_construct')
    if not args.quick:
        py('mass',18,*(['--independent'] if args.mass else []))
        py('verify_bridge',19)
        py('verify_construct')
        py('lower')
        py('bridge_mass')
        py('verify24',*(['--independent'] if args.mass else []))
    if args.stress:
        rust('study',18)
        rust('rank',16)
        py('verify_rank',16)
        py('fourrank','--census')
        py('smallcuts','--limit',16)
        py('test_glue','--limit',14)
        py('test_rank_construct','--limit',16,'--jobs',3)
        rust('radius',4)
        py('challenge')
    if args.lean or args.replay or args.mathlib:
        run('lake','build',cwd=BASE/'formal')
    if args.mathlib:
        m=args.mathlib.resolve()
        lib=Path('.lake/build/lib/lean')
        deps=[d/lib for d in sorted((m/'.lake/packages').iterdir()) if (d/lib).is_dir()]
        built=CACHE/'interop'
        built.mkdir(exist_ok=True)
        paths=[built,BASE/'formal'/lib,m/lib,*deps]
        if not (m/lib/'Mathlib/Combinatorics/SimpleGraph/LineGraph.olean').is_file():
            raise FileNotFoundError('Supply a built Mathlib tree as in interop/README.md')
        print('Checking with',m,'toolchain',(m/'lean-toolchain').read_text().strip(),flush=True)
        env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,paths))}
        for module in ['MathlibPacking','Sharpness','CycleRank','Bridgeless','SmallCuts','AllCuts']:
            cmd=['lean','-j2','--root=../interop','-o',str(built/f'{module}.olean'),f'../interop/{module}.lean']
            print('+',shlex.join(cmd),flush=True)
            subprocess.run(cmd,env=env,cwd=BASE/'formal',check=True)
    if args.replay:
        os.environ['LEAN_ABORT_ON_PANIC']='1'
        run('lake','env','lean','--run','Replay.lean',cwd=BASE/'formal')
    if args.pdf:
        out=BASE/'tmp'/'pdfs'
        out.mkdir(exist_ok=True,parents=True)
        dest=BASE/'output'/'pdf'
        dest.mkdir(exist_ok=True,parents=True)
        flags=['-interaction=nonstopmode','-halt-on-error','-output-directory=../tmp/pdfs']
        if os.name=='nt' and 'miktex' in (shutil.which('pdflatex') or '').lower():
            flags.insert(0,'--disable-installer')
        for stem,pdf in [('main','packing'),('resistance','resistance')]:
            for _ in range(2):
                run('pdflatex',*flags,stem+'.tex',cwd=BASE/'paper')
            shutil.copyfile(out/(stem+'.pdf'),dest/(pdf+'.pdf'))
    print('All requested checks completed.')
