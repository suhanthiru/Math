"""Kernel-check the additional modules after a successful build_lean.py."""
import argparse
from pathlib import Path
import re, subprocess, sys, os, shutil, hashlib

HERE=Path(__file__).resolve().parent
MODULES={
    'Alternating':('Alternate',['high','automatic','loseT','loseA','loseB']),
    'Choice':('Priority',['choose']),
    'Maximum':('Example',['maximum','audit_sound','exhibits'])
}

def check(binary):
    build=HERE/'local'/'build'
    if not (build/'Prices.olean').is_file():sys.exit('Run build_lean.py first.')
    if binary is None:
        folder=HERE/'local'/'lean-4.8.0-windows'/'bin'
        if (folder/'lean.exe').is_file():binary=folder
        elif shutil.which('lean'):binary=Path(shutil.which('lean')).absolute().parent
        else:sys.exit('Set --bin to the Lean 4.8.0 binary folder.')
    lean=binary.absolute()/('lean.exe' if os.name=='nt' else 'lean')
    env=dict(os.environ,LEAN_PATH=str(build),TEMP=str(build),TMPDIR=str(build),TMP=str(build))
    def run(*args):
        proc=subprocess.run([str(lean),*args],cwd=HERE,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
        print(proc.stdout.rstrip(),flush=True)
        if proc.returncode or 'sorry' in proc.stdout:sys.exit('Failed Lean proof.')
        return proc.stdout
    run('--version')
    allowed={'propext','Quot.sound','Classical.choice'}
    for module,(namespace,goals) in MODULES.items():
        path='lex/'+module+'.lean'
        print(path,hashlib.sha256((HERE/path).read_bytes()).hexdigest(),flush=True)
        result=run('-j','1',path)
        for goal in goals:
            needle="'Ten."+namespace+"."+goal+"' depends on axioms: "
            match=re.search(re.escape(needle)+r'\[([^\]]*)\]',result)
            if match is None or not set(match[1].split(', '))<=allowed:
                sys.exit('Review the axiom output for '+goal)
        print('PASS '+module,flush=True)
    print('PASS formal')

if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--bin',type=Path)
    check(args.parse_args().bin)
