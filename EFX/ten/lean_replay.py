"""Decompress the proof files locally and replay them with the independent Lean implementation."""
import argparse
import gzip
from pathlib import Path
import subprocess
import tempfile
import shutil
import time

def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--directory', type=Path)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--ledger',action='store_true',
        help='Check all 275 traced files, then prove coverage of their actual headers.')
    group.add_argument('--early',action='store_true',help='Check the 15 preliminary shapes instead.')
    group.add_argument('--direct',action='store_true',help='Check the 173 direct cycles instead.')
    parser.add_argument('--exe', type=Path, default=here/'local'/'replay.exe')
    parser.add_argument('--partial',action='store_true',help='Development only. Permit an incomplete list.')
    opt = parser.parse_args()
    opt.directory = opt.directory or here/('preliminary' if opt.early else 'direct' if opt.direct else 'certified')
    scratch = here/'local'
    scratch.mkdir(exist_ok=True)
    start = time.perf_counter()
    with tempfile.TemporaryDirectory(dir=scratch, prefix='unpack-') as temp:
        files = []
        dirs=[opt.directory]
        if opt.ledger:
            if opt.partial:parser.error('--ledger requires complete inputs')
            dirs += [here/'direct',here/'preliminary']
        paths = [p for d in dirs for p in sorted(d.glob('*.json.gz'))]
        for i, p in enumerate(paths):
            q = Path(temp)/f'{i}.json'
            with gzip.open(p,'rb') as src,q.open('wb') as dest:
                shutil.copyfileobj(src,dest,1024**2)
            files.append(q.name)
        if not files:
            raise SystemExit('No proof files')
        argv = [str(opt.exe.resolve())] + (['--ledger'] if opt.ledger else ['--early'] if opt.early else ['--direct'] if opt.direct else []) + ([] if opt.partial else ['--all']) + files
        subprocess.run(argv, check=True, cwd=temp)
    print('Elapsed seconds',round(time.perf_counter()-start,3))

if __name__ == '__main__':
    main()
