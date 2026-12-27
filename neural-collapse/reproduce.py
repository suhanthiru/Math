"""Offline runner. See README.md. No project files are written outside this tree."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent

def environment():
    env = os.environ.copy()
    tmp = ROOT/'.tmp'
    tmp.mkdir(exist_ok=True)
    local = [str(ROOT/'.deps')]
    if env.get('PYTHONPATH'):
        local.append(env['PYTHONPATH'])
    env.update(PYTHONPATH=os.pathsep.join(local),PYTHONDONTWRITEBYTECODE='1',
               OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',
               TEMP=str(tmp),TMP=str(tmp),TMPDIR=str(tmp),MPLCONFIGDIR=str(ROOT/'.mpl'),
               PYTHONUTF8='1')
    return env

def check_files():
    count = 0
    with (ROOT/'checksums.sha256').open(encoding='utf8') as f:
        for line in f:
            expected,name = line.rstrip().split('  ',1)
            path = (ROOT/name).resolve()
            if not path.is_relative_to(ROOT) or not path.is_file():
                raise ValueError(name)
            with path.open('rb') as data:
                actual = hashlib.file_digest(data,'sha256').hexdigest()
            if actual!=expected:
                raise ValueError('Checksum mismatch: '+name)
            count += 1
    print('Verified',count,'file hashes.')

def run(*args):
    print('Running',' '.join(args),flush=True)
    subprocess.run([sys.executable,'-B','-u',*args],check=True,cwd=ROOT,env=environment())

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',nargs='?',default='audit',choices=['audit','hashes','full','core','render','replay'])
    mode = p.parse_args().mode
    start = perf_counter()
    if mode=='hashes':
        check_files()
        return
    if mode in ('full','core','audit'):
        run('-m','unittest','discover','-v')
    if mode in ('full','core'):
        run('experiment.py','base','fork','low','full','long','digits')
        run('controls.py')
        run('summarize.py')
        run('reduced.py')
        run('validation.py','fresh','weak')
    if mode in ('full','core','replay'):
        run('decompose.py')
        run('crosscheck.py')
        run('momentum.py')
    if mode in ('full','core','audit','replay'):
        run('verify.py')
        run('check_results.py')
    if mode in ('full','render'):
        run('figures.py')
        run('print_note.py')
    print('Completed',mode,'in',round(perf_counter()-start,1),'seconds.')

if __name__=='__main__':
    main()
