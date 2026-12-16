"""Construct a complete EFX0 allocation by the proof, with exact arithmetic.

Input is a JSON array of four equally long rows. Each row contains up to ten
nonnegative integers, exact decimal numbers or quoted fractions. Output uses
zero-based good numbers. This program does not call a solver.
"""
import argparse, gzip, json, sys
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import product, permutations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT = HERE/'moves.json.gz' if (HERE/'moves.json.gz').is_file() else HERE/'certified'
N = tuple(range(4))
ALL = 1023
ITEMS = tuple(tuple(1 << g for g in range(10) if (b >> g) & 1) for b in range(1024))
CYCLES = tuple(p for n in range(2, 5) for p in permutations(N, n) if min(p) == p[0])

def need(condition, message):
    if not condition:
        raise ValueError(message)

def subsets(mask):
    b = mask
    while b:
        yield b
        b = (b-1) & mask

def parse(rows):
    need(isinstance(rows, (tuple, list)) and len(rows) == 4, 'Expected four rows')
    need(all(isinstance(r, (tuple, list)) for r in rows), 'Expected an array of arrays')
    m = len(rows[0])
    need(m <= 10 and all(len(r) == m for r in rows), 'Use zero to ten entries per row')
    need(all(type(v) in (int, str, Fraction) for r in rows for v in r),
         'Pass exact values. In Python use a string or Fraction for decimals.')
    raw = [[Fraction(v) for v in r] for r in rows]
    need(all(v >= 0 for r in raw for v in r), 'Values must be nonnegative')
    return raw

def lift(raw):
    # All old strict comparisons have an integer margin at least one
    # before lifting. The binary tie-breaker has range 0 through 1023.
    out = []
    for r in raw:
        d = lcm(*(z.denominator for z in r))
        q = [int(z*d) for z in r] + [0]*(10-len(r))
        out.append([1024*z+(1 << g) for g,z in enumerate(q)])
    return out

def verify_original(raw, allocation):
    """Evaluate every physical deletion directly, even zero-valued ones."""
    m = len(raw[0])
    need(len(allocation)==4 and sorted(g for a in allocation for g in a)==list(range(m)),
         'The proposed allocation is not a partition')
    for i in N:
        own = sum((raw[i][g] for g in allocation[i]), Fraction())
        for j in N:
            for h in allocation[j]:
                other = sum((raw[i][g] for g in allocation[j] if g != h), Fraction())
                need(own >= other, f'Failed original deletion at {(i,j,h)}')
    return 4*m

@lru_cache(maxsize=1)
def bank(path):
    """Optional compact output of pure.py --moves. The final answer is
    always checked directly on the original unmodified input values.
    """
    data=json.loads(gzip.decompress(path.read_bytes()))
    need(isinstance(data,dict) and len(data)==87,'Incomplete move bank')
    for key,(row,words) in data.items():
        need(type(row) is int and 0<=row<=4 and type(words) is list and
             all(type(u) is str and len(u)==10 and set(u)<=set('01234') for u in words),
             'Bad move bank entry '+key)
    return data

@lru_cache(maxsize=87)
def plans(folder, code):
    """Read only the physical assignments from one checked proof."""
    if folder.is_file():
        order,words=bank(folder)[code]
        return order,tuple(words)
    path = folder/(code+'.json.gz')
    data = json.loads(gzip.decompress(path.read_bytes()))
    need(data['case']==code, 'File and case disagree')
    words = list(dict.fromkeys(r[1][:10] for r in data['lines'] if r[0]=='M'))
    words.sort(key=lambda word: word.count('4'))
    return data['order'], tuple(words)

def signal(m):
    return [g for g in range(10) if (m >> g) & 1]

@lru_cache(maxsize=384)
def row_tables(row):
    """Cache immutable value and worst-deletion tables for repeated rows."""
    a = [0]*1024
    for b in range(1,1024):
        h = b & -b
        a[b] = a[b-h] + row[h.bit_length()-1]
    trim = tuple(max((a[b-h] for h in ITEMS[b]),default=0) for b in range(1024))
    return tuple(a), trim

class Instance:
    def __init__(self, raw, folder=DEFAULT):
        self.raw = raw
        self.folder = Path(folder)
        self.v, self.trim = zip(*(row_tables(tuple(row)) for row in lift(raw)))

    def accepts(self, x):
        return all(self.v[i][x[i]] >= self.trim[i][b] for i in N for b in x)

    def value(self, x):
        return tuple(self.v[i][x[i]] for i in N)

    def start(self):
        available = ALL
        x=[]
        for i in N:
            h=max(ITEMS[available],key=self.v[i].__getitem__)
            available-=h
            x.append(h)
        return x

    def paths(self, x, root):
        env = {root:[root]}
        todo = deque([root])
        while todo:
            i=todo.popleft()
            for j in N:
                if j not in env and self.v[i][x[j]]>self.v[i][x[i]]:
                    env[j] = env[i]+[j]
                    todo.append(j)
        return env

    @staticmethod
    def shift(x, path, bundle):
        y=x.copy()
        for i,j in zip(path,path[1:]):
            y[i]=x[j]
        y[path[-1]]=bundle
        return y

    def improve_path(self, x, roots=N):
        # This also detects rotations along old cycles, a preferred pool
        # subset, and every old path exchange.
        u=self.value(x)
        free=ALL-sum(x)
        for j in roots:
            paths=self.paths(x,j)
            for b in subsets(free | x[j]):
                if any(self.trim[i][b]>u[i] for i in N):
                    continue
                for i,path in paths.items():
                    if self.v[i][b]>u[i]:
                        return self.shift(x,path,b)
        return None

    def incoming(self,x):
        """At a target j record the possible (claimant, label, old part).
        Ordinary edges have label zero. Fix one claimant per source and label.
        """
        u=self.value(x)
        free=ALL-sum(x)
        links=[]
        for j in N:
            old=[(i,0,x[j]) for i in N if self.v[i][x[j]]>u[i]]
            if old:
                links.append(old)
                continue
            options=[]
            for f in ITEMS[free]:
                preferred=[]
                for i in N:
                    part=0
                    for h in sorted(ITEMS[x[j]],key=self.v[i].__getitem__,reverse=True):
                        part |= h
                        if self.v[i][part+f]>u[i]:
                            preferred.append((part.bit_count(),i,part))
                            break
                r,i,b=min(preferred)
                need(i!=j and 0<r<x[j].bit_count(),'Missing source claim')
                options.append((i,f,b))
            links.append(options)
        return links

    def rotation(self,x,cycle,chosen):
        y=x.copy()
        labels=set()
        for at,j in enumerate(cycle):
            i,f,b=chosen[j]
            if f:
                _,prev,t=chosen[i]
                q=x[i]-t
                if prev and q.bit_count()==1 and b.bit_count()==1 and self.v[i][q]>self.v[i][f]:
                    f=q
                elif f in labels:
                    return None
                else:
                    labels.add(f)
            y[i]=b+f
        return y

    def two_sources(self,x,cycle,chosen):
        pair=[j for j in cycle if chosen[j][1]]
        need(len(pair)==2,'Expected both sources on the cycle')
        claim={j:chosen[j][1]+chosen[j][2] for j in pair}
        def arc(a,b):
            start=cycle.index(a)
            return [cycle[(start+t)%len(cycle)] for t in range((cycle.index(b)-start)%len(cycle)+1)]
        # Only the later source may lose. The other source strictly gains.
        i=max(pair)
        j=next(t for t in pair if t!=i)
        if self.v[i][x[j]]>self.v[i][claim[i]]:
            y=self.shift(x,arc(j,chosen[i][0]),claim[i])
            y[i]=x[j]
            return y
        y=x.copy()
        y[i]=claim[i]
        need(self.accepts(y),'Invalid intermediate exchange')
        z=self.improve_path(y,[j])
        need(z is not None,'Missing path after the exchange')
        return z

    def lookup(self,x,cycle,chosen):
        n=len(cycle)
        sizes=[z.bit_count() for z in x]
        tags={j:(b.bit_count() if f else 0) for j,(_,f,b) in chosen.items()}
        cyc=min((cycle[k:]+cycle[:k] for k in range(n)),
                key=lambda q:tuple((sizes[i],tags[i]) for i in q))
        agents=cyc+tuple(sorted((j for j in N if j not in cyc),key=sizes.__getitem__))
        code=('T'+''.join(str(sizes[i]) for i in agents)+'s'+
              ''.join(str(tags[i]) for i in cyc)+'x'*(4-n))
        pivot,words=plans(self.folder,code)
        goods=[]
        for j in agents:
            by=j if pivot==4 else agents[pivot]
            if tags.get(j,0):
                by=chosen[j][0]
            goods.extend(sorted(ITEMS[x[j]],key=self.v[by].__getitem__,reverse=True))
        goods.append(ALL-sum(x))
        mapping=agents+(4,)
        old=self.value(x)
        for word in words:
            y=[0]*5
            for g,d in zip(goods,word):
                y[mapping[int(d)]] |= g
            if not y[4] or self.value(y)>old:
                if self.accepts(y[:4]):
                    return y[:4], code
        raise ValueError('No successful competitor in '+code)

    def step(self,x):
        need(sum(x)<ALL and self.accepts(x),'Expected a partial EFX allocation')
        h=max(ITEMS[ALL],key=self.v[0].__getitem__)
        if self.v[0][x[0]]<self.v[0][h]:
            return [h,0,0,0], 'first-priority singleton'
        y=self.improve_path(x)
        if y is not None:
            return y,'path'
        links=self.incoming(x)
        first=None
        for cycle in CYCLES:
            options=[[e for e in links[j] if e[0]==cycle[k-1]] for k,j in enumerate(cycle)]
            for way in product(*options):
                chosen=dict(zip(cycle,way))
                y=self.rotation(x,cycle,chosen)
                if y is not None:
                    return y,'cycle'
                if first is None:first=cycle,chosen
        need(first is not None and (ALL-sum(x)).bit_count()==1,'No affordable cycle with multiple free goods')
        if sum(s.bit_count()>1 for s in x)<=2:
            return self.two_sources(x,*first),'two nonsingletons'
        return self.lookup(x,*first)

    def solve(self,trace=None,seed=None):
        x=self.start() if seed is None else list(seed)
        def audit(b):
            need(len(b)==4 and all(0<=u<=ALL for u in b) and
                 all(not b[i]&b[j] for i in N for j in range(i)),'Overlapping bundles')
            need(self.accepts(b),'Invalid EFX step')
        audit(x)
        if trace is not None:trace.append(('initial',x.copy()))
        while sum(x)<ALL:
            y,kind=self.step(x)
            audit(y)
            need(sum(y)==ALL or self.value(y)>self.value(x),'Priority did not improve')
            x=y
            if trace is not None:trace.append((kind,x.copy()))
        m=len(self.raw[0])
        out=[signal(b & ((1<<m)-1)) for b in x]
        verify_original(self.raw,out)
        return out

def allocate(rows,trace=None,folder=DEFAULT):
    return Instance(parse(rows),folder).solve(trace)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',nargs='?',type=Path,help='JSON profile, default standard input')
    p.add_argument('--trace',action='store_true',help='Include steps on the padded generic profile')
    p.add_argument('--directory',type=Path,default=DEFAULT,help='Proof directory or a compact moves.json.gz bank')
    a=p.parse_args()
    rows=json.loads(a.file.read_text(encoding='utf-8-sig') if a.file else sys.stdin.read(),
                    parse_float=Fraction)
    steps=[] if a.trace else None
    allocation=allocate(rows,steps,a.directory)
    result={'allocation':allocation,'EFX0':True,'original_tests':4*len(rows[0])}
    if steps is not None:
        result['lifted_steps']=[dict(reason=r,bundles=[signal(t) for t in b]) for r,b in steps]
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
