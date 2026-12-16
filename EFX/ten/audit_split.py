"""Certify split leaves and independently check closure under all label orders."""
from pathlib import Path
from itertools import permutations,product
import json,argparse
from check_sat import proof,read,require
from track import pairs,shape,get_census,checked,report

def matches(source,pattern):
    for perm in permutations(source):
        d={};r={}
        for row,want in zip(perm,pattern):
            if len(row)<len(want):break
            if any(d.setdefault(x,y)!=y or r.setdefault(y,x)!=x for x,y in zip(row,want)):break
        else:return True
    return False

def branches(parent,plan):
    if not plan:
        yield parent;return
    j=int(plan[0])
    for g in range(10):
        if g in parent[j]:continue
        a=list(parent);a[j]+=g,
        yield from branches(tuple(a),plan[1:])

def registry(logs):
    regs={}
    for file in logs:
        if not Path(file).is_file():continue
        for line in Path(file).read_text().splitlines():
            r=json.loads(line)
            if r['answer']!='unsat':continue
            d,h=read(r['path'])
            require(h==r['digest'] and r['prefix']==d['prefix'],'mismatched log')
            p=tuple(map(tuple,d['prefix']))
            if p not in regs or r['total']<regs[p]['total']:regs[p]=r
    return regs

def cover(code,plan,regs):
    used=set()
    for raw in branches(pairs(code),plan):
        p=next((t for t in regs if matches(raw,t)),None)
        if p is None:return None
        used.add(p)
    return sorted(regs[p]['path'] for p in used)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('folders',nargs='*')
    p.add_argument('--solver',default='m22');p.add_argument('--limit',type=int,default=950000)
    p.add_argument('--logs',default='satchecks.jsonl;audit1.jsonl;audit2.jsonl;leaf1.jsonl')
    p.add_argument('--plans',default='1;0;2;3;01')
    p.add_argument('--out',default='joint.json')
    p.add_argument('--only',default='')
    a=p.parse_args();logs=a.logs.split(';')
    regs=registry(logs)
    census=get_census()
    attempted=set()
    while True:
        todo=[]
        for folder in a.folders:
            for file in Path(folder).glob('*.json'):
                if file in attempted:continue
                key=tuple(tuple(map(int,r)) for r in file.stem.split(','))
                if key in regs:continue
                if a.only and not any(shape(pairs(k))==shape(key) for k in a.only.split(';')):continue
                todo.append(file)
        if not todo:break
        file=min(todo,key=lambda f:f.stat().st_size);attempted.add(file)
        r=proof(file,a.solver,False,a.limit)
        print(file,r['answer'],r['conflicts'],r['total'],flush=True)
        with Path(logs[-1]).open('a') as stream:print(json.dumps(r),file=stream)
        if r['answer']=='unsat':regs[tuple(map(tuple,r['prefix']))]=r
    direct=checked(logs); manifest={}
    for code in census:
        c=shape(pairs(code))
        if c in direct:
            manifest[code]=dict(plan='',files=[direct[c]['path']]);continue
        group={p:r for p,r in regs.items() if min(map(len,p))>=2 and shape(p)==c}
        if not group:continue
        for plan in a.plans.split(';'):
            used=cover(code,plan,group)
            if used:
                manifest[code]=dict(plan=plan,files=used)
                direct[c]=True
                print('covered',code,census[code],plan,len(used))
                break
    report(census,direct)
    Path(a.out).write_text(json.dumps(manifest,indent=2)+'\n')
if __name__=='__main__':main()
