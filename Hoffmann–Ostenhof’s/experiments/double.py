"""Drive double.rs from the catalogue rows. E.g. python experiments/double.py 22"""
from pathlib import Path
import gzip,subprocess,sys,shutil
binary=Path('tmp')/('double.exe' if sys.platform=='win32' else 'double')
n=int(sys.argv[1])
with subprocess.Popen([binary],stdin=subprocess.PIPE) as p:
    for i in range(4,n+1,2):
        key=f'cub{i:02d}.g6'+('.gz' if i==22 else '')
        with gzip.open('data/tables/'+key+'.tsv.gz') as f:
            shutil.copyfileobj(f,p.stdin)
    p.stdin.close()
    if p.wait()!=0:raise RuntimeError('pair search failed')
