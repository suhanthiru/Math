"""Run upstream integer verifier on Windows, adapting only toolchain and file paths."""
from pathlib import Path
import os, runpy, subprocess, sys
sys.path[:0]=[str(Path('jeong/search').resolve()),str(Path('.deps').resolve())]
if os.name=='nt':
    llvm=next(Path('.deps').glob('llvm-mingw-*/bin'),None)
    if llvm:
        os.environ['PATH']=str(llvm.resolve())+os.pathsep+os.environ['PATH']
        os.add_dll_directory(str(llvm.resolve()))
    run=subprocess.run
    def portable(args,*a,**kw):
        if isinstance(args,str): return run(args,*a,**kw)
        args=[os.path.relpath(x) if os.path.isabs(x) and x.startswith(os.getcwd()) else x for x in args]
        if args[0]=='c++' and llvm:
            args=[str(llvm/'clang++.exe'),'-static','-Wno-unused-command-line-argument','-fno-sanitize=undefined',*args[1:]]
            if '-shared' in args:
                args+=['-Wl,--export-all-symbols']
            else:
                args[args.index('-o')+1]+='.exe'
        elif args[0].endswith('independent_exact_oracle'):
            args[0]+='.exe'
        print('Running',*args,flush=True)
        return run(args,*a,**kw)
    subprocess.run=portable
sys.argv=['jeong/search/exactify_five_root.py','--certificate','jeong/certificate/K4_turan_order7_certificate.json',
          '--threads','6','--cache','october/cache','--output','october/recheck.json',*sys.argv[1:]]
runpy.run_path(sys.argv[0],run_name='__main__')
