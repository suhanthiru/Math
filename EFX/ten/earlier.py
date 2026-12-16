"""A second verification of the size reduction, independent of Lemmas 2–5.
Only old deletion inequalities and, optionally, the disjunction of the 24
priority orders are permissible initial facts. No selected claims or edges.
"""
from pathlib import Path
import argparse, gzip, json, sys, hashlib
from itertools import combinations_with_replacement
from collections import Counter
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from pure import items, N, gt, normalize, need, leaf

def inventory():
    covers=set()
    for s in combinations_with_replacement(range(1,7),4):
        if sum(s)>9: continue
        if sum(s)==9 and s.count(1)<=1: continue
        covers.add('T'+''.join(map(str,s))+'sxxxx')
    need(len(covers)==15,'wrong number of preliminary shapes')
    return covers

cases=inventory()

def start(code,pivot,rule):
    need(type(code)==str and code in cases,'unknown shape')
    need(type(pivot)==int and pivot==4 and type(rule)==int and rule in (2,7),'header')
    x=[];used=0
    for c in code[1:5]:
        x.append(((1<<int(c))-1)<<used)
        used+=int(c)
    facts=set()
    if rule==7:
        facts.add(frozenset(range(2,26)))
    for i in N:
        for j in N:
            if i!=j:
                for g in items[x[j]]:
                    c=normalize([gt(i,x[i],x[j]-g)])
                    if c is not None:
                        facts.add(c)
    return x,facts

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--directory',type=Path,default=HERE/'preliminary')
    p.add_argument('--partial',action='store_true')
    a=p.parse_args()
    done=set()
    total=Counter()
    for path in sorted(a.directory.glob('*.json.gz')):
        raw=gzip.decompress(path.read_bytes())
        doc=json.loads(raw)
        code=doc['case']
        need(code not in done and path.name==code+'.json.gz','mislabelled proof')
        c=leaf(doc,start)
        print(code,dict(c),hashlib.sha256(raw).hexdigest())
        done.add(code);total.update(c)
    print('Preliminary shapes',len(done),'of 15',dict(total))
    if not a.partial:need(done==cases,'incomplete shape list')

if __name__=='__main__':main()
