import sys
import gzip
from pathlib import Path
nmax=int(sys.argv[1]) if len(sys.argv)>1 else 22
with open('tmp/five_inputs.txt','wb') as out:
    for n in range(10,nmax+1,2):
        s=''
        if n==22:s='.gz'
        f=Path(f'data/tables/cub{n:02d}.g6{s}.tsv.gz')
        k=0
        with gzip.open(f) as source:
            for row in source:
                if not row.endswith(b'\t-\t-\t-\t-\n'):continue
                out.write(row.split(b'\t',1)[0]+b'\n')
                k+=1
        print(n,k,flush=True)
