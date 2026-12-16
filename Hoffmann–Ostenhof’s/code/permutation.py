"""Replay the parity comparison after compiling code/permutation.rs."""
import argparse
from pathlib import Path
import subprocess
from replay import binary,sources
from hashlib import sha256
import gzip

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-n',type=int,default=22)
    args=p.parse_args()
    limit=min(args.max_n,22)
    rows=[]
    for filename,count,digest in sources():
        if not filename.name.startswith("cub") or int(filename.name[3:5])>limit: continue
        print(filename.name,flush=True)
        proc=subprocess.Popen([binary('permutation')],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        with gzip.open(filename) as z:
            n=0;h=sha256()
            for r in z:
                n+=1
                h.update(r.partition(b'\t')[0]+b'\n')
                proc.stdin.write(r)
        proc.stdin.close()
        head,res=proc.stdout.read().decode().splitlines()
        if proc.wait()!=0 or n!=count or n!=int(res.split(',')[1]) or h.hexdigest()!=digest:
            raise ValueError(filename)
        if not rows:rows.append(head)
        if rows[0]!=head:raise ValueError('header')
        rows.append(res)
        print(res,flush=True)
    if limit==22:
        if len(rows)!=11:raise ValueError('inputs')
        Path('data/permutation.csv').write_bytes(('\n'.join(rows)+'\n').encode('ascii'))
if __name__=='__main__':main()
