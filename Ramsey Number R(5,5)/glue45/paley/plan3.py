"""Independently select the classes and call the checkers with their actual words.
Run from this directory. The 91 positive entries are certified by verify7.rs.
"""
from itertools import combinations
from pathlib import Path
from subprocess import run
import argparse

six = {1141:15, 1197:25, 1269:35, 1270:36, 1457:41, 1465:46,
       3441:68, 3443:69, 3875:84}
extra = {15,25,41,46,68}
seven = {39598,104052,104099}
expected = {116,117,235,236,237,1140,1184,1185,1187,1191,1194,1196,
            1198,1260,1268,1456,3440,3873}

def require(b,what):
    if not b: raise ValueError(what)

def diamond(w):
    return any(sum((w>>(j*(j-1)//2+i))&1 for i,j in combinations(s,2))>=5
               for s in combinations(range(6),4))

def plan(src,recipes=six,mixed=seven):
    good = {6:set(),7:set()}
    for row in src.splitlines():
        ans,n,w,*_=row.split()
        if ans=='Y' and int(n) in good:
            good[int(n)].add(int(w))
    x,y=good[6],good[7]
    require((len(x),len(y))==(33,24),'size of class list')
    first={w for w in x if diamond(w)}
    require(first=={119,239,1214,1460,1468,1469},'diamond classes')
    require(set(recipes)<=x-first,'invalid equal-side word')
    require(x-first-set(recipes)==expected,'equal-side coverage')
    require(max(w.bit_count() for w in expected)==6,'equal-side edge cap')
    require({w for w in y if w.bit_count()>=9}==set(mixed),'mixed coverage')
    require(max(w.bit_count() for w in y-set(mixed))==8,'mixed edge cap')
    require(len(set(recipes.values()))==len(recipes),'repeated file label')
    print('Six vertices, removed by diamond',sorted(first),flush=True)
    print('Six vertices, separate proofs',sorted(recipes),flush=True)
    print('Six vertices, remaining',sorted(expected),flush=True)
    print('Seven vertices, separate proofs',sorted(mixed),flush=True)
    print('Seven vertices, remaining',sorted(y-set(mixed)),flush=True)
    return sorted(recipes.items()),sorted(mixed)

def replay(general,orbit):
    eq,mx=plan(Path('all.cert').read_text())
    for word,index in eq:
        spec=str(word)+(f'=extra{index}.all' if index in extra else '')
        run([general,f'proof{index}.trees',spec],check=True)
    for word in mx:
        run([orbit,str(word),f'dual{word}.trees',f'dual{word}.all'],check=True)
    print('VERIFIED all nine equal-side and three mixed-side cases requested by this plan',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--replay',nargs=2,metavar=('GENERAL','ORBITS'))
    a=p.parse_args()
    if a.replay:
        replay(*(str(Path(x).resolve(strict=True)) for x in a.replay))
    else:
        plan(Path('all.cert').read_text())
