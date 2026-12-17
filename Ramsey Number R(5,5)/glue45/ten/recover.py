"""Read a hash-pinned PACE result archive. Write only fixed project file names.
python -B recover.py receipts/JOB.tgz HASH STATE [LO HI] [--compare]
"""
import sys,tarfile,re
from pathlib import Path
from hashlib import sha256
from checkshard import inspect
from reconcile import check,compare

def receive(name,h,code,lo='0',hi='12'):
    check(code in ('16','17g0','17g1','17g2','17g3','116','117','216','217','218'),'state')
    lo,hi=int(lo),int(hi)
    check(0<=lo<hi<=12,'range')
    src=Path(name)
    check(sha256(src.read_bytes()).hexdigest()==h,'corrupt archive')
    want={f'audit{code}_{i}_{i+1}.rows':i for i in range(lo,hi)}
    inputs={}
    logs=[]
    with tarfile.open(src,'r:gz') as arc:
        for rec in arc:
            if rec.isdir():continue
            check(rec.isfile() and rec.size<67108864,'unexpected member')
            path=Path(rec.name).name
            if path.endswith('.log'):
                logs.append(arc.extractfile(rec).read().decode('utf8'))
                continue
            check(path in want and path not in inputs,('unexpected file',path))
            inputs[path]=arc.extractfile(rec).read()
    check(set(inputs)==set(want),'incomplete set')
    check(len(logs)==len(want),'missing logs')
    for path,i in want.items():
        digest=sha256(inputs[path]).hexdigest()
        check(sum(digest in log and path in log for log in logs)==1,('log hash mismatch',path,digest))
        data=Path(path)
        if data.exists():check(data.read_bytes()==inputs[path],'conflicting result')
        else:
            with data.open('xb') as out:out.write(inputs[path])
        print('ARCHIVE',code,i,digest,flush=True)
        inspect(code,i)
    print('VERIFIED return',code,src.name,h,'range',lo,hi,flush=True)

if __name__=='__main__':
    args=sys.argv[1:]
    finish='--compare' in args
    if finish:args.remove('--compare')
    receive(*args)
    if finish:compare(args[2])
