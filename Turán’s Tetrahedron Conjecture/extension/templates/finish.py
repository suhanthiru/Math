"""Close every deferred seven-colour record and identify all equality cases.
Reads the complete logs produced by prove.cpp. See the proof for the
necessary conditions used to retain equality candidates. Stdlib only.
"""
import sys,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from repair import *
if not __debug__:raise RuntimeError('Assertions must be enabled')
allV=set(V)

def shape(t):
    reps=tuple(i for i in V if all((j,i) not in t.twins for j in range(i)))
    first=[next(r for r in reps if i==r or (r,i) in t.twins) for i in V]
    if len(reps)==3:
        target=dict(zip(reps,range(3)))
        arcs={(i,(i+1)%3) for i in range(3)}
        rain={(0,1,2)}
        name='cyclic'
    else:
        assert len(reps)==6
        arcs={tuple(map(int,s)) for s in '02 03 12 14 24 25 31 35 40 43 50 51'.split()}
        rain={tuple(map(int,s)) for s in '012 013 123 014 024 134 234 025 125 035 235 045 145 345'.split()}
        name='two layers'
    def val(i,j,k):
        a,b,c=sorted((i,j,k))
        return int((a,b,c) in rain or (a==b and (a,c) in arcs) or (b==c and (c,a) in arcs))
    for pm in permutations(range(len(reps))):
        g=dict(zip(reps,pm))
        loc=tuple(g[f] for f in first)
        if all(t.table[i,j,k]==val(loc[i],loc[j],loc[k]) for i,j,k in product(V,repeat=3)):
            return name,loc
    raise AssertionError("Wrong shape")

def flat(t):
    # A positive equality point at any curvature closure gives two
    # nonnegative endpoints deleting single colours. Both supports must
    # be covered by cores stationary there, by the six-colour theorem.
    def covered(j):
        S=allV-{j}
        return set().union(*(set(q) for q,d in t.stations if j not in q and all(d[u]==5 for u in S)))==S
    return [(i,j) for i,j in pairs if covered(i) and covered(j)]

def check_anchor(t,h):
    W=triples[h]
    assert W in t.good
    # Check the partition given by unique predecessors in the core.
    pred=[]
    for i in V:
        a,=[j for j in W if (j,i) in t.arcs]
        pred.append(a)
    assert all(t.sum((i,),(j,),W)==2-(pred[i]==pred[j]) for i,j in mons(V,2))
    return set().union(*map(set,t.good))==allV

def stable(file):
    with open(file,encoding='ascii') as f:
        lines=sorted(' '.join(row.split())+'\n' for row in f if row.strip())
    return hashlib.sha256(''.join(lines).encode('ascii')).hexdigest()

def run(base='seven'):
    for suffix in ('.tsv','.special'):
        print(base+suffix,'normalized SHA-256',stable(base+suffix),flush=True)
    specials=list(read_cases(base+'.special'))
    assert len(specials)==len(set(tuple(row[:3]) for row in specials))
    todo=Counter(r[0] for r in specials)
    bad=Counter(r[0] for r in specials if r[3]==-1)
    events=Counter()
    ids=set();bases=set()
    with open(base+'.tsv') as f:
        for row in f:
            parts=row.split()
            i,b=map(int,parts[:2])
            assert i not in ids and b not in bases
            ids.add(i);bases.add(b)
            a=dict(zip(parts[2::2],map(int,parts[3::2]),strict=True))
            assert a['anchors']+a['trees']==a['records']
            assert a['bad']==bad[i] and a['potential']==todo[i]
            assert a['tree_possible']==0 and a['length']<=10000
            if not a['bad']:
                assert a['nodes']+a['trees']==2*(a['degree']+a['curvature']+a['mixed'])
            for k,v in a.items():
                if k in ('depth','length','largest'):events[k]=max(events[k],v)
                else:events[k]+=v
    assert ids==set(range(21480)) and set(todo)<=ids
    print('Run',events,flush=True)
    assert events['orientation_orbits']==2142288 and events['orientation_mass']==3**21
    assert events['labelled']==398344168371 and events['records']==81768143
    assert events['anchors']==13600110 and events['tight']==5215
    counts=Counter()
    for i,d,e,mode,h in sorted(specials):
        t=Template(d,e)
        if mode==-1:
            typ,*info=process(t)
            assert typ in ('TREE','PSD','BALANCED')
            if typ=='TREE':assert not flat(t)
            counts[typ]+=1
            print(i,d,e,typ,*info,flush=True)
        else:
            assert mode==1
            if not check_anchor(t,h):counts['not covered']+=1;continue
            name,loc=shape(t)
            counts[name]+=1
            print(i,d,e,name,'map',*loc,flush=True)
    assert sum(counts.values())==events['potential']
    print('Summary',counts)
if __name__=='__main__':run(*sys.argv[1:])
