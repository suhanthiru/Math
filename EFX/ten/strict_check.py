"""Check stricter priority proofs. Every move, even a complete one, must
pay for an improvement. Uses only the standard library and pure.py.
"""
from pathlib import Path
from collections import Counter
import sys,json,gzip,hashlib,argparse
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pure import state,N,orders,need,gt,normalize,arithmetic,propagate,ints,items,cases

def priority_clause(x,rule,word,gate):
    """Negate the sufficient conditions for a strict priority improvement."""
    need(type(word)==str and len(word) in (10,11) and type(gate)==int,'bad move')
    y=[0]*4
    for g,c in enumerate(word[:10]):
        need(c in '01234','owner out of range')
        if c!='4':
            y[int(c)] |= 1<<g
    need(len(word)==10 or word[10] in '123456789abcdef','bad projection')
    projected=int(word[10:],16) if len(word)==11 else 0
    changed=[i for i in N if x[i]!=y[i]]
    need(changed,'no changed agent')
    if gate==0:
        gain=set(changed)
        out=[]
    else:
        need(rule==7 and gate in range(2,26),'bad priority gate')
        gain={next(i for i in orders[gate-2] if i in changed)}
        out=[-gate]
    for i in N:
        floor=y[i]
        if projected>>i&1:
            need(i in changed,'unchanged projection')
            floor=x[i]
            gain.add(i)
        if i in gain:
            out.append(gt(i,x[i],y[i]))
        for j in N:
            if i==j:continue
            for g in items[y[j]]:
                if y[j]-g!=floor:out.append(gt(i,y[j]-g,floor))
    return normalize(out)

def verify(d,header=state):
    need(type(d)==dict and set(d)=={'case','rule','order','lines'},'fields')
    x,facts=header(d['case'],d['order'],d['rule'])
    clauses=[]
    counts=Counter()
    for k,r in enumerate(d['lines']):
        try:
            need(type(r)==list and len(r) in (2,3),'record')
            counts[r[0]]+=1
            if r[0]=='F' and len(r)==2:
                c=ints(r[1])
                need(c in facts,'unknown assumption')
            elif r[0]=='M' and len(r)==3:
                c=priority_clause(x,d['rule'],r[1],r[2])
            elif r[0]=='A':
                c=arithmetic(r[1],r[2] if len(r)==3 else [1]*len(r[1]))
            elif r[0]=='R' and len(r)==3:
                c=propagate(r[1],r[2],clauses)
            else:
                raise ValueError('unknown record')
            need(c is not None and all(-t not in c for t in c),'tautology')
            clauses.append(c)
        except Exception as ex:
            raise ValueError((d['case'],k,r[0],str(ex))) from ex
    need(clauses and not clauses[-1],'missing contradiction')
    return counts

def check(path):
    raw=gzip.decompress(path.read_bytes())
    d=json.loads(raw)
    return d['case'],verify(d),hashlib.sha256(raw).hexdigest()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--directory',default=HERE/'strict',type=Path)
    p.add_argument('--partial',action='store_true')
    a=p.parse_args()
    target={code for code in cases if '1' not in code[1:5]}
    need(len(target)==11,'inventory')
    total=Counter()
    done=set()
    for path in sorted(a.directory.glob('*.json.gz')):
        key,stats,digest=check(path)
        need(key in target and key not in done and path.name==key+'.json.gz','inventory mismatch')
        done.add(key)
        total.update(stats)
        print(key,dict(stats),digest,flush=True)
    print(len(done),'of',len(target),sum(total.values()),dict(total))
    if done!=target:
        print('INCOMPLETE',sorted(target-done))
        if not a.partial:sys.exit(1)
    else:print('PASS strict priorities on all 11 patterns')
if __name__=='__main__':main()
