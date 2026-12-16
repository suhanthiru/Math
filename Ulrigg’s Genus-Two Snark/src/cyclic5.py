"""Additional order-40 square test under minimality. Read the cyc5 parents."""
import argparse
import hashlib
import json
import time
import itertools
from run import DATA, OUT, source, chunks, ordered, check
from expand import part, labels
from audit import one

PARENT = DATA/'hog'/'38.05.sn.cyc5.g6.gz'
DIGEST = 'cff7b26de3eaa4b99794ee465583d5215c1770710aa296ed2768348015d05441'
NROWS = 1925620
TASKS = {
    'squares':(part, labels),
    'audit':(one,['parents','eligible_edges','colorings','marks','partial_permutations','hits'])
}
SIZE=120*4096

def digest():
    with PARENT.open('rb') as f:
        check(hashlib.file_digest(f,'sha256').hexdigest()==DIGEST)

def files(task):
    return OUT/(task+'40.tsv'), OUT/(task+'40.json')

def prefix(rows,columns):
    for k,row in enumerate(rows):
        i,d,*a=row.split()
        check(int(i)==k and len(d)==64 and len(a)==len(columns) and int(a[-1])==0)
        yield d,list(map(int,a))

def confirm(task,stream=None):
    table,_=files(task)
    columns=TASKS[task][1]
    text=table.read_bytes()
    check(text.endswith(b'\n'))
    head,*rows=text.decode().splitlines()
    check(head.split()==['block','sha256']+columns)
    data=list(prefix(rows,columns))
    for d,a in data:
        if stream is not None:
            raw=next(stream)
            check(hashlib.sha256(raw).hexdigest()==d)
            check(raw.count(b'\n')==a[0])
    return data

def calculate(task,jobs,resume=False,stop=None):
    fn,columns=TASKS[task]
    t=time.time()
    table,rpt=files(task)
    with source(PARENT) as f:
        stream=chunks(f,SIZE)
        prev=confirm(task,stream) if resume else []
        aggregate=[sum(x[1][j] for x in prev) for j in range(len(columns))]
        if stop is not None:stream=itertools.islice(stream,max(0,stop-len(prev)))
        count=len(prev)
        with table.open('a' if resume else 'w',encoding='utf-8',newline='\n') as log:
            if not resume:
                log.write('\t'.join(['block','sha256']+columns)+'\n')
            print(task,'starting at',count,aggregate,flush=True)
            for d,nums,*out in ordered(fn,stream,jobs):
                if any(out):
                    (OUT/(task+'40-candidate.txt')).write_bytes(out[0])
                check(not any(out) and nums[-1]==0)
                aggregate=[a+b for a,b in zip(aggregate,nums)]
                log.write('\t'.join(map(str,[count,d]+nums))+'\n')
                log.flush()
                count+=1
                if count%10==0 or count<4:
                    print(task,count,aggregate,round(time.time()-t,1),flush=True)
        if aggregate[0]!=NROWS:
            check(stop is not None and count==stop)
            print(task,'bounded prefix only',count)
            return
        if task=='squares':check(aggregate[1]==3*38*NROWS)
        rpt.write_text(json.dumps(dict(zip(columns,aggregate)),indent=2)+'\n')
    print(task,'complete',count,aggregate,round(time.time()-t,1),flush=True)

def validate(offline=False):
    reference=None
    for task in TASKS:
        if offline:
            data=confirm(task)
        else:
            with source(PARENT) as f:
                raw=chunks(f,SIZE)
                data=confirm(task,raw)
                check(next(raw,None) is None)
        sums=[sum(v) for v in zip(*[x[1] for x in data])]
        check(sums[0]==NROWS and sums[-1]==0)
        check(len(data)==(NROWS+4095)//4096 and all(x[1][0]==4096 for x in data[:-1]))
        if task=='squares':check(sums[1]==3*38*NROWS)
        check(json.loads(files(task)[1].read_text())==dict(zip(TASKS[task][1],sums)))
        ids=[(d,a[0]) for d,a in data]
        check(reference is None or ids==reference)
        reference=ids
        print(task,'checked',len(data),sums,flush=True)

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('task',nargs='?',default='both',choices=['both','squares','audit','check','records'])
    arg.add_argument('-j',type=int,default=4)
    arg.add_argument('--resume',action='store_true')
    arg.add_argument('--stop',type=int,help='end after this many blocks, retaining a resumable prefix')
    opt=arg.parse_args()
    if opt.task!='records':digest()
    for task in TASKS:
        if opt.task in [task,'both']:
            calculate(task,opt.j,opt.resume,opt.stop)
    if opt.task in ['both','check','records'] and opt.stop is None:
        validate(opt.task=='records')
