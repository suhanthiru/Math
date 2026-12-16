"""Verify cycle certificates with a separate solver and independent coverage."""
from check_terminal import read_terminal,proof
from check_cycles import k1
from pathlib import Path
from collections import Counter
import argparse,json,hashlib,time

def signature(d):
    return 'T'+''.join(str(x.bit_count()) for x in d['base'])+'s'+''.join('x' if t<0 else str(t) for t in d['tags'])
def accepted(logs):
    found={}
    for log in logs:
        if not Path(log).is_file():continue
        for line in Path(log).read_text().splitlines():
            r=json.loads(line)
            if r['answer']!='unsat':continue
            d,h=read_terminal(r['path'])
            if h!=r['digest'] or d['rule']!=r['rule'] or d['tags']!=r['tags'] or d['base']!=r['base']:raise ValueError(r['path'])
            code=signature(d)
            if d['rule'] not in (2,7):continue
            if code not in found or r['total']<found[code]['total']:found[code]=r
    return found
def report(need,found):
    todo=sorted(need-set(found))
    groups=lambda k:''.join(sorted(k[1:5]))
    print('remaining',len(todo),'of',len(need),dict(Counter(map(groups,todo))),flush=True)
    return todo
def main():
    p=argparse.ArgumentParser()
    p.add_argument('folders',nargs='*')
    p.add_argument('--solver',default='m22')
    p.add_argument('--logs',default='checkedT.jsonl;replayT.jsonl')
    p.add_argument('--limit',type=int,default=500000)
    p.add_argument('--steps',type=int,default=250)
    p.add_argument('--out',default='cycle_status')
    a=p.parse_args()
    need=k1()
    logs=a.logs.split(';');found=accepted(logs);attempted=set()
    for _ in range(a.steps):
        jobs=[]
        for folder in map(Path,a.folders):
            for f in folder.glob('T*s*.json'):
                if f.stem not in need or f.stem in found or f in attempted:continue
                jobs.append(f)
        if not jobs:break
        file=min(jobs,key=lambda f:f.stat().st_size)
        attempted.add(file)
        doc,digest=read_terminal(file)
        if file.stem!=signature(doc):raise ValueError(file)
        if doc['rule'] not in (2,7):continue
        r=proof(file,a.solver,a.limit)
        if digest!=r['digest']:raise ValueError(file)
        with Path(logs[-1]).open('a') as out:print(json.dumps(r),file=out)
        print(file,r['answer'],r['conflicts'],r['total'],flush=True)
        if r['answer']=='unsat':found[file.stem]=r
    todo=report(need,found)
    Path(a.out+'.txt').write_text('\n'.join(todo)+'\n')
    Path(a.out+'.json').write_text(json.dumps({k:found[k] for k in sorted(need&set(found))},indent=2)+'\n')
if __name__=='__main__':main()
