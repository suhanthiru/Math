"""Portable driver. All child processes get raw bytes. Results do not depend on worker count."""
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import argparse
import gzip
import lzma
import hashlib
import json
import os
import re
import subprocess
import time
from maps import DATA, OUT, ROOT, B_CODE, check

SIZES = {10:1,18:2,20:6,22:31,24:155,26:1297,28:12517,30:139854,32:1764950,
         34:25286953,36:404899916,38:1051945967}
BIN = ROOT/'work'
SUFFIX = '.exe' if os.name=='nt' else ''

def exe(name):
    return str(BIN/(name+SUFFIX))

def build(names):
    BIN.mkdir(exist_ok=True)
    for name in names:
        subprocess.run(['rustc','--edition','2021','-O',str(ROOT/'src'/(name+'.rs')),
                        '-o',exe(name)],check=True)

def catalog(n):
    if n==38:
        return DATA/'hog'/'38.05.sn.cyc4.g6.xz'
    return DATA/'hog'/(f'{n}.04.sn.cyc4.g6'+('.gz' if n>=30 else ''))

def source(path):
    return {'.gz':gzip.open,'.xz':lzma.open}.get(path.suffix,open)(path,'rb')

def small():
    cases = [('Petersen','centre',catalog(10).read_bytes(),[0,0,0,0,20,0]),
             ('Blanusa','centre',(B_CODE+'\n').encode(),[0,0,0,2]),
             ('outer','arm',b''.join(catalog(n).read_bytes() for n in (10,18,20)),[8,0,0]),
             ('direct','all',b''.join(catalog(n).read_bytes() for n in SIZES if n<=24),[0]*15),
             ('planar','planar',b''.join(catalog(n).read_bytes() for n in SIZES if n<=22),[0]*4),
             ('known','full',b'UQ???GAKGO?GA_C@O?ACG?AG_AGBO?GBAG??P??G\n',[1])]
    for tag,mode,raw,expect in cases:
        res = subprocess.check_output([exe('rotation'),mode],input=raw)
        nums = [int(a) for a in re.findall(rb'positive: (\d+)',res)]
        check(nums == expect, f'{tag} {nums} != {expect}')
        if tag=='outer':
            check(b'marked: 2919, simple: 2919, positive: 8, clean: 5,' in res)
        (OUT/(tag+'.log')).write_bytes(res)
        print(tag,nums,flush=True)

def chunks(stream,size):
    while raw:=stream.read(size):
        if not raw.endswith(b'\n'):
            raw+=stream.readline()
        yield raw

def ordered(fn,seq,jobs):
    pending = deque()
    with ThreadPoolExecutor(jobs) as pool:
        for x in seq:
            pending.append(pool.submit(fn,x))
            if len(pending)>=jobs*2:
                yield pending.popleft().result()
        while pending:
            yield pending.popleft().result()

def screen_chunk(raw):
    p=subprocess.run([exe('screen')],input=raw,check=True,capture_output=True)
    rows,total,kept=map(int,p.stderr.split())
    check(rows==raw.count(b'\n')+(not raw.endswith(b'\n')))
    return (rows,total,kept,p.stdout)

def repeat_chunk(raw):
    p=subprocess.run([exe('recheck')],input=raw,check=True,capture_output=True)
    return (*map(int,p.stderr.split()),p.stdout)

def recheck(n,jobs):
    path=catalog(n)
    before=time.time()
    rows=total=kept=0
    with source(path) as raw, survivor(n).open('rb') as expect:
        for r,t,k,bs in ordered(repeat_chunk,chunks(raw,3214321),jobs):
            check(expect.read(len(bs))==bs, 'survivors mismatch')
            rows+=r; total+=t; kept+=k
        check(expect.read(1)==b'')
    original=json.loads((OUT/f'screen{n}.json').read_text())
    check((rows,total,kept)==(SIZES[n],original['marks'],original['kept']))
    print('independent screen',n,rows,total,kept,'identical',round(time.time()-before,2),'s',flush=True)

def survivor(n):
    return OUT/f'kept{n}.txt'

def screen(n,jobs):
    path=catalog(n)
    with path.open('rb') as f:
        digest=hashlib.file_digest(f,'sha256').hexdigest()
    with (DATA/'sha256.txt').open() as f:
        expected={p:h for h,p in map(str.split,f)}
    check(expected[path.name]==digest, f'catalogue hash {n}')
    lines=marks=survive=0
    before=time.time()
    with source(path) as f, survivor(n).open('wb') as out:
        for r,t,k,b in ordered(screen_chunk,chunks(f,4*1024**2),jobs):
            check(t==r*(3*n//2))
            lines+=r; marks+=t; survive+=k
            out.write(b)
    check(lines==SIZES[n])
    stats=dict(n=n,rows=lines,marks=marks,kept=survive,
               input_sha256=digest,output_sha256=hashlib.sha256(survivor(n).read_bytes()).hexdigest())
    (OUT/f'screen{n}.json').write_text(json.dumps(stats,indent=2)+'\n')
    print('screen',n,lines,marks,survive,round(time.time()-before,2),'s',flush=True)

def solve_chunk(raw):
    p=subprocess.check_output([exe('rotation'),'kept'],input=raw)
    return p

def solve(n,jobs):
    before=time.time()
    total=nodes=hits=0
    with survivor(n).open('rb') as f, (OUT/f'rot{n}.log').open('wb') as out:
        for p in ordered(solve_chunk,chunks(f,16384),jobs):
            out.write(p)
            nums=list(map(int,re.findall(rb': (\d+)',p.split(b'# (')[-1])))
            check(len(nums)==6 and nums[0]==nums[1])
            total+=nums[0]; hits+=nums[2]; nodes+=nums[-1]
    check(total==json.loads((OUT/f'screen{n}.json').read_text())['kept'])
    stats=dict(n=n,solved=total,positive=hits,nodes=nodes)
    (OUT/f'solve{n}.json').write_text(json.dumps(stats,indent=2)+'\n')
    print('solve',n,total,hits,nodes,round(time.time()-before,2),'s',flush=True)

def check_paths_chunk(raw):
    return list(map(int,subprocess.check_output([exe('paths')],input=raw).split()))

def paths(n,jobs):
    before=time.time()
    stats=[0]*5
    with survivor(n).open('rb') as f:
        for t in ordered(check_paths_chunk,chunks(f,40000),jobs):
            check(len(t)==5)
            stats=[x+y for x,y in zip(stats,t)]
    r=json.loads((OUT/f'screen{n}.json').read_text())
    check(stats[0]==r['kept'])
    check(stats[-1]==0)
    doc=dict(zip(['tested','inconsistent','weight','nodes','hits'],stats))
    (OUT/f'paths{n}.json').write_text(json.dumps(doc,indent=2)+'\n')
    print('paths',n,*stats,round(time.time()-before,2),'s',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('task',choices=['build','small','screen','solve','run','recheck','paths'])
    parser.add_argument('orders',type=int,nargs='*')
    parser.add_argument('-j','--jobs',type=int,default=6)
    args=parser.parse_args()
    OUT.mkdir(exist_ok=True)
    if args.task in ['build','run']:
        build(['rotation','screen','recheck','paths'])
    if args.task in ['small','run']:
        small()
    for n in args.orders or [n for n in SIZES if n<=34]:
        if args.task in ['screen','run']:
            screen(n,args.jobs)
        if args.task in ['recheck','run']:
            recheck(n,args.jobs)
        if args.task in ['paths','run']:
            paths(n,args.jobs)
        if args.task in ['solve','run']:
            solve(n,args.jobs)
