"""Decompress the proof files locally and replay them with the independent Lean implementation."""
import argparse
import gzip
from pathlib import Path
import subprocess
import tempfile
import time

def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--directory', type=Path, default=here/'certified')
    parser.add_argument('--exe', type=Path, default=here/'local'/'replay.exe')
    parser.add_argument('--partial',action='store_true',help='Development only. Permit an incomplete list.')
    opt = parser.parse_args()
    scratch = here/'local'
    scratch.mkdir(exist_ok=True)
    start = time.perf_counter()
    with tempfile.TemporaryDirectory(dir=scratch, prefix='unpack-') as temp:
        files = []
        for i, p in enumerate(sorted(opt.directory.glob('*.json.gz'))):
            q = Path(temp)/f'{i}.json'
            q.write_bytes(gzip.decompress(p.read_bytes()))
            files.append(str(q))
        if not files:
            raise SystemExit('No proof files')
        argv = [str(opt.exe.resolve())] + ([] if opt.partial else ['--all']) + files
        subprocess.run(argv, check=True)
    print('Elapsed seconds',round(time.perf_counter()-start,3))

if __name__ == '__main__':
    main()
