"""Account for independently replayed coarse regions. Timeouts have no weight."""
import argparse,hashlib,json,gzip,itertools
from pathlib import Path
from math import perm
from collections import Counter

def shape(rows):
    # Independent graph invariant. For each ordering of the four arcs record
    # which of the eight endpoint occurrences designate the same good.
    # Minimize the resulting equality pattern, not the good labels.
    rep=()
    for order in itertools.permutations(rows):
        x=sum((list(r[:2]) for r in order),[])
        u=tuple(x.index(g) for g in x)
        if not rep or u<rep:rep=u
    return rep

def pairs(s):
    return tuple(tuple(map(int,s[k:k+2])) for k in range(0,8,2))

def multiplicity(code):
    # Embed the abstract graph in ten labelled goods in all ways sending
    # one of its distinct arcs to (0,1), modulo vertex automorphisms.
    arcs=pairs(code)
    verts=set(code)
    marked=len(set(arcs))
    perms=set()
    for ordering in itertools.permutations(arcs):
        lab={}
        for (a,b),(c,d) in zip(arcs,ordering):
            if lab.setdefault(a,c)!=c or lab.setdefault(b,d)!=d:break
        else:
            if len(set(lab.values()))==len(verts):
                perms.add(tuple(sorted(lab.items())))
    n,r=divmod(marked*perm(8,len(verts)-2),len(perms))
    if r:raise ValueError(code)
    return n

def checked(logs):
    from check_sat import read
    d={}
    for log in logs:
        if not Path(log).exists():continue
        for line in Path(log).read_text().strip().splitlines():
            z=json.loads(line)
            if z['answer']!='unsat':continue
            a,h=read(z['path'])
            if h!=z['digest'] or a['prefix']!=z['prefix']:raise ValueError(z['path'])
            if list(map(len,a['prefix']))!=[2]*4:continue
            k=shape(a['prefix'])
            if k not in d or z['total']<d[k]['total']:d[k]=z
    return d

def get_census():
    census=json.loads(Path('census.json').read_text())
    # Check all coefficients independently. If the distinct graphs account
    # for all the names, the proof classes cover the repeated-top problem.
    for code,n in census.items():
        a=pairs(code)
        if not(len(code)==8 and all(x!=y for x,y in a) and len(set(code[::2]))<4):raise ValueError(code)
        if multiplicity(code)!=n:raise ValueError(('coefficient',code,n))
    if len(set(shape(pairs(k)) for k in census))!=len(census):raise ValueError('duplicates')
    from math import comb
    if sum(census.values())!=comb(92,3)-comb(9,3)*9**3:raise ValueError('incomplete')
    return census

def report(census,d):
    left=Counter();tallies=Counter()
    for code,n in census.items():
        k=shape(pairs(code))
        top=len(set(code[::2]))
        if k not in d:left[top]+=n
        tallies[top]+=n
    print('distinct tops / checked / open / all')
    for i in (3,2,1):print(i,tallies[i]-left[i],left[i],tallies[i])
    print('total',sum(tallies.values())-sum(left.values()),sum(left.values()),sum(tallies.values()),len(d),'verified graphs')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--logs',default='satchecks.jsonl')
    p.add_argument('--out',type=Path)
    p.add_argument('--list',action='store_true')
    a=p.parse_args()
    census=get_census()
    d=checked(a.logs.split(';'))
    r={}
    for code,n in sorted(census.items(),key=lambda e:-e[1]):
        key=shape(pairs(code))
        if key in d:
            r[code]=d[key]
            if a.list:print(code,n,r[code]['path'])
    report(census,r2:={shape(pairs(k)):v for k,v in r.items()})
    if a.out:a.out.write_text(json.dumps(r,indent=2)+'\n')
