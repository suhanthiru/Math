"""Validate the stored tables offline. Run in the root after compiling the Rust programs.

python code/replay.py --matchings       compare all initial and deletion decisions through 22
python code/replay.py --flows --jobs 3  reproduce each table byte-for-byte (decompressed)
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import islice
from pathlib import Path
import argparse
import gzip
import re
import subprocess
import sys

def binary(name):
    return str(Path('tmp')/(name+('.exe' if sys.platform=='win32' else '')))

def sources():
    for name in ['inputs','extra_inputs']:
        for row in Path('data',name+'.txt').read_text(encoding='ascii').splitlines():
            f,count,digest=row.split()
            yield Path('data','tables',f+'.tsv.gz'),int(count),digest

def search(batch):
    data,table=batch
    cmd=[binary('census'),'--check']
    if data[0]-63<=16:cmd.append('--witness')
    actual=subprocess.run(cmd,input=data,stdout=subprocess.PIPE,check=True).stdout.replace(b'\r\n',b'\n')
    if actual!=table:
        for x,y in zip(actual.splitlines(),table.splitlines(),strict=True):
            if x!=y:raise ValueError((x,y))
        raise ValueError('newline mismatch')

def chunks(f,expected,digest,length):
    h=sha256(); size=0
    while table:=b''.join(islice(f,length)):
        data=b''.join(x.partition(b'\t')[0]+b'\n' for x in table.splitlines())
        h.update(data);size+=data.count(b'\n')
        yield data,table
    if size!=expected or h.hexdigest()!=digest:raise ValueError('input digest or size mismatch')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--matchings',action='store_true')
    p.add_argument('--flows',action='store_true')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--max-n',type=int,default=62)
    p.add_argument('--min-n',type=int,default=4)
    args=p.parse_args()
    if not (args.flows or args.matchings) or args.jobs<1:p.error('select a mode and positive job count')
    results=[]
    with ThreadPoolExecutor(args.jobs) as pool:
        for path,count,digest in sources():
            # A compact distribution ships only the small tables. All the
            # catalogue filenames encode their order in the first numeral.
            n=int(re.search(r'\d+',path.name).group())
            run_m=args.matchings and n<=22
            if n<args.min_n or n>args.max_n or not(run_m or args.flows):continue
            with gzip.open(path) as f:
                if f.peek(1)[0]-63!=n:raise ValueError('order mismatch: '+path.name)
                length=20000 if n<=22 else 2000
                stream=chunks(f,count,digest,length)
                if run_m:
                    proc=subprocess.Popen([binary('matchings')],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
                k=0
                while batch:=list(islice(stream,2*args.jobs)):
                    if run_m:
                        for _,table in batch:proc.stdin.write(table)
                    if args.flows:list(pool.map(search,batch))
                    k+=sum(data.count(b'\n') for data,_ in batch)
                    if k%(25*length)<2*length*args.jobs:print(f'{path.name} {k}/{count}',file=sys.stderr,flush=True)
                if run_m:
                    proc.stdin.close()
                    out=proc.stdout.read().decode('ascii').splitlines()
                    if proc.wait()!=0 or len(out)!=2 or int(out[1].split(',')[1])!=count:
                        raise ValueError(path)
                    if not results:results.append(out[0])
                    if out[0]!=results[0]:raise ValueError('header')
                    results.append(out[1])
                    print(out[1],flush=True)
                print(f'OK {path.name}, {count:,} graphs',flush=True)
    if results and args.max_n>=22 and args.min_n<=4:
        Path('data/matchings.csv').write_bytes(('\n'.join(results)+'\n').encode('ascii'))

if __name__=='__main__':main()
