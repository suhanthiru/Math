"""Re-run the regression tests and the smaller independent checks.

Use after building Lean and replaying the proof with replay_all.py --table.
This suite complements the proof replay. Passing these tests by itself
does not certify existence.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
groups={
    'exchange':(
        'check_cycles.py',
        'priority_check.py',
        'exchange_tests.py',
        'paired_first.py --test',
        'alternating.py',
        'singleton.py --test --verify',
        'singleton.py --classic --verify',
        'seven.py',
        'wider.py',
        'stress.py --bottom 3000',
        'all_example.py',
    ),
    'certificates':(
        'check_bottom.py',
        'lean_bottom.py --controls',
        'adversarial.py --samples 20000 --exe local/replay.exe',
        'paired_first.py --verify',
    ),
    'construction':(
        'coverage.py',
        'threshold.py',
        'lex_example.py --moves moves.json.gz',
        'obstruction.py --moves moves.json.gz',
        'example.py --lookup --directory moves.json.gz',
        'exercise.py --directory moves.json.gz --deep --random 2000',
        'regions.py --mode all --directory moves.json.gz',
    ),
}

def hash_file(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def run(group,root):
    work=HERE/'local'
    work.mkdir(exist_ok=True)
    root.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,TEMP=str(work),TMPDIR=str(work),TMP=str(work),PYTHONUTF8='1')
    target=root/(group+'.txt')
    tmp=target.with_suffix('.pending')
    with tmp.open('w',encoding='utf-8',newline='\n') as log:
        def out(row):
            print(row,flush=True)
            print(row,file=log,flush=True)
        out('Python '+sys.version.split()[0])
        if group=='construction':
            out('Move bank SHA256 '+hash_file(HERE/'moves.json.gz'))
        if group=='certificates':
            for exe in ['replay','bottom']:
                out(exe+' SHA256 '+hash_file(work/(exe+'.exe')))
        for cmd in groups[group]:
            start=time.perf_counter()
            out('\npython -I -S -u '+cmd)
            args=[sys.executable,'-I','-S','-u']+cmd.split()
            with subprocess.Popen(args,cwd=HERE,env=env,stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT,text=True,encoding='utf-8',
                                  errors='replace') as proc:
                for line in proc.stdout:
                    out(line.rstrip())
                if proc.wait()!=0:
                    raise SystemExit('Control failed. See '+str(tmp))
            out('Elapsed %.2f s'%(time.perf_counter()-start))
        out('\nPASS '+group)
    tmp.replace(target)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=HERE/'local'/'controls')
    parser.add_argument('--group',choices=tuple(groups))
    a=parser.parse_args()
    for group in ([a.group] if a.group else groups):
        run(group,a.output)
