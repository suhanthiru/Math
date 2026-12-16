"""Run the order +2 square calculation on consecutive blocks of the parent catalogue."""
import argparse
import hashlib
import json
import subprocess
import time
from run import catalog, source, ordered, exe, chunks, OUT, SIZES, build
from maps import check

labels=['parents','doublings','eligible_edges','colored_deletions','coarse_children',
        'tested_children','tested_marks','path_nodes','hits']

def part(raw):
    p=subprocess.run([exe('squares')],input=raw,check=True,capture_output=True)
    nums=list(map(int,p.stderr.split()))
    check(len(nums)==len(labels) and nums[0]==raw.count(b'\n'))
    check(nums[-1]==p.stdout.count(b'\n'))
    return hashlib.sha256(raw).hexdigest(), nums,p.stdout

def expand(n,jobs):
    h=json.loads((OUT/f'screen{n}.json').read_text())['input_sha256']
    with catalog(n).open('rb') as f:
        check(hashlib.file_digest(f,'sha256').hexdigest()==h)
    start=time.time()
    agg=[0]*len(labels)
    with source(catalog(n)) as f, (OUT/f'squares{n+2}.tsv').open('w',encoding='utf-8',newline='\n') as tsv, \
            (OUT/f'squares{n+2}.hits').open('wb') as out:
        tsv.write('\t'.join(['block','sha256']+labels)+'\n')
        for k,(digest,nums,b) in enumerate(ordered(part,chunks(f,4*1024**2),jobs)):
            agg=[a+b for a,b in zip(agg,nums)]
            tsv.write('\t'.join(map(str,[k,digest]+nums))+'\n')
            tsv.flush()
            out.write(b)
            if (k+1)%500==0:
                print(k+1,agg,round(time.time()-start,1),flush=True)
    check(agg[0]==SIZES[n] and agg[1]==3*n*SIZES[n])
    (OUT/f'squares{n+2}.json').write_text(json.dumps(dict(zip(labels,agg)),indent=2)+'\n')
    print('squares',n+2,agg,round(time.time()-start,2),'s',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('parents',nargs='*',type=int)
    ap.add_argument('-j','--jobs',type=int,default=6)
    ap.add_argument('--build',action='store_true')
    a=ap.parse_args()
    if a.build:
        build(['squares'])
    for n in a.parents or [n for n in SIZES if n<=36]:
        expand(n,a.jobs)
