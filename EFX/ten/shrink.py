"""Try shorter RUP proofs on the same primitive premises; check each accepted improvement."""
from pathlib import Path
from collections import Counter
from verify import leaf,menu,state,check_file
from emit import drup
import json,gzip,random,time,argparse
def optimize(d,backend,order,limit):
    x,_=state(d['case'],d['order'],d['rule'])
    raw=[r for r in d['lines'] if r[0]!='R']
    if order==1:raw=raw[::-1]
    if order==2:raw.sort(key=lambda c:c[0])
    if order>=3:random.Random(order).shuffle(raw)
    variables=[None];nums={}
    def num(t):
        if abs(t) not in nums:
            nums[abs(t)]=len(variables);variables.append(abs(t))
        return nums[abs(t)] if t>0 else -nums[abs(t)]
    def value(t):return variables[t] if t>0 else -variables[-t]
    cs=[]
    for r in raw:
        c=menu(x,d['rule'],r[1],r[2]) if r[0]=='M' else r[1]
        cs.append([num(t) for t in sorted(c,key=lambda i:(abs(i),i<0))])
    steps=drup(cs,len(variables),backend,limit)
    output=[];renumber={}
    for row in steps:
        if len(row)==1:r=raw[row[0]-1]
        else:
            stop=row.index(0)
            r=['R',[value(t) for t in row[1:stop]],[renumber[t] for t in row[stop+1:]]]
        renumber[row[0]]=len(output)
        output.append(r)
    return {**d,'lines':output}
def compress(path,out,choices,limit):
    t=time.perf_counter()
    blob=path.read_bytes();start=len(blob)
    best=json.loads(gzip.decompress(blob))
    stats=leaf(best);desc=[len(best['lines'])]
    for profile in choices.split(';'):
        backend,key=profile.split(',')
        try:
            target=optimize(best,backend,int(key),limit)
        except (RuntimeError,ValueError) as e:
            desc.append(str(e)[:40]);continue
        desc.append(len(target['lines']))
        attempt=gzip.compress(json.dumps(target,separators=(',',':')).encode('ascii'),6,mtime=0)
        if len(attempt)>=len(blob):continue
        test=leaf(target)
        blob,best,stats=attempt,target,test
    out.mkdir(exist_ok=True,parents=True)
    dest=out/path.name
    if not dest.exists() or dest.stat().st_size>len(blob):dest.write_bytes(blob)
    print(best['case'],start,'->',len(blob),desc,dict(stats),round(time.perf_counter()-t,3),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('files',nargs='*',type=Path)
    a.add_argument('--src',type=Path,default=Path('proofs'))
    a.add_argument('--out',type=Path,default=Path('trimmed'))
    a.add_argument('--limit',type=int,default=60000)
    a.add_argument('--choices',default='g42,0;g3,3;g42,2')
    p=a.parse_args()
    if p.files:
        for f in p.files:compress(f,p.out,p.choices,p.limit)
    else:
        while True:
            q=sorted((f for f in p.src.glob('T*.json.gz') if not (p.out/f.name).is_file()),key=lambda f:-f.stat().st_size)
            if not q:break
            compress(q[0],p.out,p.choices,p.limit)
