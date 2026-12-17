"""Compare the two independent computations, without relying on completion order."""
from collections import Counter
from pathlib import Path
import sys

def check(ok,reason):
    if not ok:raise ArithmeticError(reason)

def parse(s):
    d,*v=s.split()
    check(v,'absent record')
    if v==['-']:return int(d),()
    a=tuple(tuple(map(int,x.split(','))) for x in v)
    check(all(len(u)==3 and u[0]>=u[1]>=u[2]>=0 for u in a),'invalid counters')
    return int(d),a

def labelled(s):
    vals=tuple(map(int,s.split()))
    check(len(vals)==26 and vals[0:2]==(22,10),'malformed graph')
    return vals

def rows(src,peek):
    with open(src,encoding='ascii') as f:
        for s in f:
            if peek and not s.endswith('\n'):return
            yield s.strip()

def compare(code,peek=False):
    other={}
    for s in rows(f'state{code}.counts',peek):
        k,data=parse(s)
        check(k not in other,'duplicate generator D')
        other[k]=data
    g=Counter(map(labelled,rows(f'state{code}.txt',peek)))
    check(all(c==1 for c in g.values()),'duplicate generator leaf')
    need=set(range(12))
    seen=set()
    found=Counter()
    pairs=visits=checked=total=0
    files=sorted(Path().glob(f'audit{code}_*_*.rows'))
    check(files,'no independent enumeration')
    for path in files:
        end=None;cnt=ng=nsteps=npairs=0
        opened=set()
        for line in rows(path,peek):
            check(end is None,'data after close')
            kind,values=line.split(' ',1)
            if kind=='G':
                label=labelled(values)
                check(label[3] in opened,'wrong shard for G')
                found[label]+=1;ng+=1
            elif kind=='D':
                idx,data=parse(values)
                check(idx not in seen,'overlap in D')
                seen.add(idx);opened.add(idx)
                if not peek or idx in other:
                    check(other.get(idx)==data,f'mismatch at {code} D={idx}')
                    checked+=1
                cnt+=1;npairs+=len(data);nsteps+=sum(u[0] for u in data)
            else:
                check(kind=='Z','invalid tag')
                tag,*info=values.split()
                check(tag==code,'wrong terminal state')
                lo,hi,n,r,h,k,t,leaves=map(int,info)
                end=(lo,hi)
                check(0<=lo<hi<=12 and need>=set(range(lo,hi)),'duplicate residues')
                need.difference_update(range(lo,hi))
                check((cnt,npairs,nsteps,ng)==(r,k,t,leaves),'footer mismatch')
                check(total==0 or total==n,'size mismatch')
                total=n
                if not peek:
                    check(len(other)==n,'wrong D cardinality')
                    target={v for i,v in enumerate(sorted(other)) if lo<=i%12<hi}
                    check(target==opened,'wrong D shard')
                    check(all(len(other[d]) in (0,h) for d in opened),'incorrect root count')
        if not peek:check(end is not None,'shard not complete')
        pairs+=npairs;visits+=nsteps
    check(all(c==1 for c in found.values()),'repeated independently enumerated leaf')
    if peek:
        check(Counter({k:v for k,v in g.items() if k[3] in seen and k[3] in other})==
              Counter({k:v for k,v in found.items() if k[3] in other}),'different leaves on finished work')
        print('PARTIAL COMPARISON',code,'matched D records',checked,'of',len(seen),'checked independently so far')
        return
    check(not need and seen==set(other),'incomplete D coverage')
    check(g==found,'different successful graphs')
    print('VERIFIED matching enumerations of',code,'on',checked,'D records,',pairs,'pairs,',visits,'nodes and',len(g),'labelled graphs')
if __name__=='__main__':
    args=sys.argv[1:]
    partial='--peek' in args
    if partial:args.remove('--peek')
    check(args,'specify state names')
    for state in args:compare(state,partial)
