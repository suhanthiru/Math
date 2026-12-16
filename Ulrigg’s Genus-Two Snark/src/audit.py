"""Independent audit from parent files. Rerun after expand.py has made the TSVs."""
from run import (SIZES, exe, source, catalog, ordered, chunks, build, OUT, check)
import json
import argparse
import subprocess
import time
import hashlib
import csv

def one(raw):
    proc=subprocess.run([exe('square_audit')],input=raw,check=True,capture_output=True)
    nums=list(map(int,proc.stderr.split()))
    check(nums[0]==raw.count(b'\n') and len(nums)==6)
    check(nums[-1]==0 and not proc.stdout)
    return hashlib.sha256(raw).hexdigest(),nums

def audit(n,jobs):
    start=time.time()
    agg=[0]*6
    target=n+2
    names=['parents','eligible_edges','colorings','marks','partial_permutations','hits']
    with source(catalog(n)) as f, (OUT/f'audit{target}.tsv').open('w',newline='\n') as out:
        out.write('\t'.join(['block','sha256']+names)+'\n')
        for k,(key,nums) in enumerate(ordered(one,chunks(f,4*1024**2),jobs)):
            agg=[a+b for a,b in zip(agg,nums)]
            out.write('\t'.join(map(str,[k,key]+nums))+'\n')
            out.flush()
            if (k+1)%500==0:
                print(k+1,agg,round(time.time()-start,1),flush=True)
    check(agg[0]==SIZES[n])
    (OUT/f'audit{target}.json').write_text(json.dumps(dict(zip(names,agg)),indent=2)+'\n')
    print('audit',target,agg,round(time.time()-start,2),'s',flush=True)

def check_chunks(n):
    counts=[]
    for name in ['squares','audit']:
        with (OUT/f'{name}{n+2}.tsv').open() as f:
            lines=list(csv.DictReader(f,delimiter='\t'))
        check([int(r['block']) for r in lines]==list(range(len(lines))))
        total=json.loads((OUT/f'{name}{n+2}.json').read_text())
        check(all(sum(int(block[key]) for block in lines)==total[key] for key in total))
        check(total['parents']==SIZES[n] and total['hits']==0)
        counts.append([(r['sha256'],r['parents']) for r in lines])
    check(counts[0]==counts[1])
    print('verified identical input blocks',n,len(counts[0]),flush=True)

def controls():
    cases=json.loads((OUT/'differential.json').read_text())['contractions']
    data=''.join(c['code']+'\n' for c in cases).encode()
    res=subprocess.run([exe('square_audit'),'--direct'],input=data,capture_output=True,check=True)
    hits={(int(i)-1,int(j)):int(k) for i,j,k in map(str.split,res.stdout.decode().splitlines())}
    check(all(hits.get((i,c['mark']),0)==len(c['maps']) for i,c in enumerate(cases)))
    print('literal enumeration controls OK',len(cases),flush=True)

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('parents',type=int,nargs='*')
    arg.add_argument('--build',action='store_true')
    arg.add_argument('--check',action='store_true',help='just compare input blocks and totals')
    arg.add_argument('-j','--jobs',type=int,default=6)
    args=arg.parse_args()
    if args.build:
        build(['square_audit'])
    controls()
    sizes=args.parents or [k for k in SIZES if k<=36]
    if not args.check:
        for n in sizes:
            audit(n,args.jobs)
    for n in sizes:
        check_chunks(n)
