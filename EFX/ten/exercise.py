"""Build explicit local states for the 142 patterns, and test the constructive proof.

These are partial EFX profiles before lexicographic maximization. They are not
counterexamples. No solver is used. See README.md for the construction.
"""
import argparse, json, sys, random
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import N,Instance,need,parse,signal,allocate,verify_original
from circuits import roots,lives,name

def profile(pattern,priority,k=1,include_early=False):
    cycle,off=pattern
    n=len(cycle)
    sizes=[s for s,_ in cycle]+list(off)
    blocks=[];start=0
    for size in sizes:
        blocks.append(list(range(start,start+size)))
        start+=size
    need(start==10-k,'inventory')
    rows=[[0]*start+[120]*k for _ in N]
    x=[sum(1<<g for g in block) for block in blocks]
    for i,block in enumerate(blocks):
        for g in block:rows[i][g]=1200//len(block)
    for j,block in enumerate(blocks):
        i=(j-1)%n if j<n else next(q for q in range(n) if q!=priority[0])
        r=cycle[j][1] if j<n else 0
        if r:
            for g in block[:r]:rows[i][g]=1140//r
        else:
            if len(block)==1 and i==priority[0] and not include_early:return None
            for g in block:rows[i][g]=1320//len(block)
    return parse([rows[i] for i in priority]), [x[i] for i in priority]

def check_step(inst,x,y):
    need(inst.accepts(x) and inst.accepts(y),'EFX violated')
    need(all(not y[i]&y[j] for i in N for j in range(i)),'overlap')
    need(sum(y)==1023 or inst.value(y)>inst.value(x),'no improvement')

def exercise(folder,partial,deep):
    counts=Counter()
    missing=set();done=set()
    for pat in roots():
        key=name(pat)
        for priority in permutations(N):
            raw,x=profile(pat,priority,include_early=True)
            early=any(v>sum(raw[0][h] for h in signal(x[0])) for v in raw[0])
            inst=Instance(raw,folder)
            need(inst.accepts(x),'old EFX')
            need(inst.improve_path(x) is None,'an old path is affordable')
            try:
                y,how=inst.step(x)
            except FileNotFoundError as e:
                if not partial or not lives(pat) or Path(e.filename).name!=key+'.json.gz':raise
                missing.add(key)
                counts['pending']+=1
                continue
            check_step(inst,x,y)
            expected='first-priority singleton' if early else key if lives(pat) else 'cycle'
            need(how==expected,(key,how,priority))
            if deep:
                verify_original(raw,inst.solve(seed=x))
            counts['early' if early else 'certificate' if lives(pat) else 'direct']+=1
            done.add(key)
    need(len(done | missing)==142 and sum(counts.values())==24*142,'pattern mismatch')
    print('Fully tested patterns',len(done-missing),'of 142',dict(counts),'deep',deep)
    if missing:print('Pending',len(missing),' '.join(sorted(missing)))

def fuzz(folder,n):
    r=random.Random(5198)
    profiles=[[[]]*4,[[0]*10]*4,[[1]*10]*4,[[0]*3]*3+[[1,2,3]],
              [['0','1/3','0.25','7','1/3','19/23']]*4]
    for k in range(n):
        m=10 if k%3 else r.randrange(11)
        weights=[0,0,0,1,1,1,1,2,5,10**70] if k%4<2 else range(31)
        data=[[r.choice(weights) for g in range(m)] for i in N]
        if k%4==0:
            for row in data:row.sort(reverse=True)
        if k%4==1:data[3]=[0]*m
        if k%4==2:data[0]=[Fraction(v,1+r.randrange(1,17)) for v in data[0]]
        profiles.append(data)
    counts=Counter();longest=0
    for data in profiles:
        tr=[]
        alloc=allocate(data,tr,folder)
        vals=parse(data)
        # Direct calculation with no bitsets, comparing each surviving good sum.
        need(sorted(sum(alloc,[]))==list(range(len(vals[0]))),'partition')
        for i,row in enumerate(vals):
            own=sum(row[h] for h in alloc[i])
            for target in alloc:
                for h in target:
                    need(own>=sum(row[g] for g in target if g!=h),'raw comparison')
        counts.update(k if not k.startswith('T') else 'case' for k,x in tr)
        longest=max(longest,len(tr)-1)
    print('Exact original input tests',len(profiles),'longest run',longest,'steps',dict(counts))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--directory',type=Path,default=HERE/'certified')
    p.add_argument('--partial',action='store_true')
    p.add_argument('--deep',action='store_true')
    p.add_argument('--random',type=int,default=200)
    a=p.parse_args()
    exercise(a.directory,a.partial,a.deep)
    if a.random:fuzz(a.directory,a.random)
