"""Four local allocations for the nine three-cycle patterns of Proposition 9a.

For a profile with an assignable pattern of first choices of multiplicities
2,1,1 this constructor needs at most the other 78 residual proof files.
Use --verify to replay those 78 files independently. By default read a JSON
profile of nonnegative rational values as in allocate.py.
"""
from pathlib import Path
from itertools import permutations, product
from collections import Counter
from fractions import Fraction
import sys, json, argparse

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import ALL, ITEMS, N, DEFAULT, Instance, lift, parse, need, verify_original, row_tables
from four_exchange import exchange

NINE=frozenset(('T1233s012x','T1242s012x','T1323s011x','T1332s011x','T1332s012x',
                 'T1242s013x','T1422s011x','T1332s022x','T1422s021x'))

class Paired(Instance):
    def lookup(self,x,cycle,chosen):
        if len(cycle)==3 and sum(x).bit_count()==9:
            cs=[cycle[k:]+cycle[:k] for k in range(3)]
            for s,a,b in cs:
                p=next(i for i in N if i not in cycle)
                order=(s,a,b,p)
                sizes=''.join(str(x[i].bit_count()) for i in order)
                tags=''.join(str(chosen[i][2].bit_count() if chosen[i][1] else 0)
                             for i in (s,a,b))
                key='T'+sizes+'s'+tags+'x'
                if key not in NINE:continue
                need(b<a and b<p,'The agent who envies the singleton must precede a and p.')
                moves,y=exchange(tuple(x[i] for i in order),tuple(self.v[i] for i in order),
                                 chosen[a][2],chosen[b][2],ALL-sum(x))
                out=[y[order.index(i)] for i in N]
                need(self.accepts(out) and self.value(out)>self.value(x),
                     'Four-move lemma failed on '+key)
                return out,'priority '+str(moves)
        return super().lookup(x,cycle,chosen)

def assigned(raw):
    tops=[tuple(i for i,v in enumerate(row) if v==max(row)) for row in raw]
    for names in product(*tops):
        if len(set(names))==3:
            order=sorted(N,key=lambda i:-names.count(names[i]))
            return order,names
    raise ValueError('No first-choice assignment with multiplicities 2,1,1. Use allocate.py.')

def paired(rows,folder=DEFAULT,steps=None):
    raw=parse(rows)
    order,names=assigned(raw)
    rows=[raw[i] for i in order]
    inst=Paired(rows,folder)
    lifted=lift(rows)
    # Exchange binary tie-breaker bits so the desired weak first
    # choice becomes a strict first choice, even on an all-zero row.
    for j,i in enumerate(order):
        g=names[i]
        lifted[j][g]+=512-(1<<g)
        lifted[j][9]+=(1<<g)-512
        need(max(range(10),key=lifted[j].__getitem__)==g,'wrong favorite')
    inst.v,inst.trim=zip(*(row_tables(tuple(row)) for row in lifted))
    chosen=inst.solve(trace=steps)
    y=[chosen[order.index(i)] for i in N]
    verify_original(raw,y)
    return y

def test():
    from circuits import roots,name
    from exercise import profile,check_step
    count=Counter()
    for pat in roots():
        key=name(pat)
        if key not in NINE: continue
        for order in permutations(N):
            if order.index(2)>=min(order.index(1),order.index(3)):continue
            raw,x=profile(pat,order,include_early=True)
            inst=Paired(raw)
            roles=tuple(order.index(i) for i in N)
            s,a,b,p=roles
            inc=inst.incoming(x)
            cycle=(s,a,b)
            chosen={j:next(row for row in inc[j] if row[0]==cycle[k-1])
                    for k,j in enumerate(cycle)}
            y,why=inst.lookup(x,cycle,chosen)
            check_step(inst,x,y)
            need(why.startswith('priority'),'short exchange was not used')
            count[key]+=1
    need(len(count)==9 and set(count.values())=={8},count)
    print('Nine patterns, all eight applicable priority orders',dict(count))
    for sample in [[[0]*3]*4,[[1]*10]*4,[[1,2,2,1],[0,3,0,1],[3,0,1,1],[0,0,1,5]]]:
        paired(sample)
    print('Ties, all zeros and a prescribed common top passed.')

def verify(folder):
    import pure
    need(NINE.issubset(pure.cases),'unknown excluded cycle')
    counts=Counter()
    for key in sorted(pure.cases-NINE):
        code,c,sha=pure.check_file(folder/(key+'.json.gz'))
        need(key==code,'mislabelled proof')
        print(code,dict(c),sha,flush=True)
        counts.update(c)
    print('78 residual cases checked for the 2,1,1 argument',dict(counts),sum(counts.values()))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path,nargs='?')
    parser.add_argument('--directory',type=Path,default=HERE/'certified')
    action=parser.add_mutually_exclusive_group()
    action.add_argument('--verify',action='store_true')
    action.add_argument('--test',action='store_true')
    opt=parser.parse_args()
    if opt.verify:verify(opt.directory)
    elif opt.test:test()
    else:
        profile=json.loads(opt.file.read_text(encoding='utf-8-sig') if opt.file else sys.stdin.read(),
                           parse_float=Fraction)
        print(json.dumps({'allocation':paired(profile,opt.directory),'EFX0':True}))
