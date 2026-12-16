"""Integer contraction encoder. Inputs are LHS *masses*. No orbit identification.
The covering-edge reduction for each named domain is proved in the manuscript.
"""
import itertools as it
import math, time, json, gzip
from pathlib import Path
from threading import Timer

def masks(n):
    return [sum(1<<i for i in s) for r in range(1,n+1)
            for s in it.combinations(range(n),r)]

def vector(n, spec):
    words=spec.replace(" ","").split(">=")
    assert len(words)==2
    q={m:0 for m in masks(n)}
    for sign,word in zip((1,-1),words):
        for t in word.split("+"):
            r=t.lstrip("0123456789")
            a=int(t[:-len(r)] or 1)
            m=sum(1<<('ABCDEFGHIJKLMN'[:n]+'O').index(c) for c in r)
            if m>>n: m^=(1<<(n+1))-1
            q[m]+=sign*a
    return list(q.values())

def terms(v,k=1):
    n=len(v).bit_length()
    assert len(v)==(1<<n)-1 and math.gcd(*v)==1 and k>=1
    pos=[(m,k*a) for m,a in zip(masks(n),v) if a>0]
    neg=[(m,-k*a) for m,a in zip(masks(n),v) if a<0]
    return n,pos,neg

def vertices(pos,mode):
    """'real' = endpoints compatible. 'full' = all endpoints.
    'equal' = endpoints compatible within weight classes.
    'unit' = all integer masses, with distinct-support incompatibilities removed.
    'grid' = all integer masses. 'unit' and 'grid' test the same existence problem.
    """
    assert mode in ('full','real','unit','grid','equal')
    dec=[0]*len(pos)
    no,up=[],[]
    for i,(m,w) in enumerate(pos):
        js=[j for j,(u,t) in enumerate(pos) if j>i and mode not in ('full','grid')
            and (mode!='equal' or w==t)]
        no.append([j for j in js if not (m&pos[j][0])])
        up.append([j for j in js if (m&pos[j][0])==m])
    def generate(i):
        if i<0:
            yield tuple(dec)
            return
        dec[i]=0
        yield from generate(i-1)
        if any(dec[j] for j in no[i]) or any(dec[j]<pos[j][1] for j in up[i]): return
        for a in (range(1,pos[i][1]+1) if mode in ('grid','unit') else [pos[i][1]]):
            dec[i]=a
            yield from generate(i-1)
    yield from generate(len(pos)-1)

def pins(n,terms):
    return [tuple(w if m>>i&1 else 0 for m,w in terms) for i in range(n+1)]

def dist(x,y):return sum(abs(a-b) for a,b in zip(x,y))

def pairs(dom,mode):
    if mode=='subset':
        for x,y in it.combinations(dom,2):
            yield x,y,dist(x,y)
    else:
        for x in dom:
            for i,c in enumerate(x):
                if c:
                    d=1 if mode in ('grid','unit') else c
                    y=x[:i]+(c-d,)+x[i+1:]
                    if y in dom:yield x,y,d

def solve(v,k=1,mode='real',*,reduced=False,subset=None,timeout=60,backend='cadical195',
          cnf_path=None,table_path=None,max_points=25000,max_variables=4000000,force=True,
          pin_pairs=False):
    """If subset given use all ambient pairs. Write formula only if fully constructed."""
    from pysat.solvers import Solver
    from pysat.card import CardEnc,EncType
    now=time.monotonic
    start=now()
    n,pos,neg=terms(v,k)
    pinX,pinY=pins(n,pos),pins(n,neg)
    if subset is not None: mode='subset'
    dom=dict.fromkeys(it.islice((vertices(pos,mode) if subset is None
                                 else it.chain(pinX,subset)),max_points+1))
    assert all(x in dom for x in pinX)
    stats=dict(points=len(dom),k=k,mode=mode,reduced=reduced)
    if len(dom)>max_points:return dict(stats,status='limit'),None
    nv,nc=1,0
    # Signed literals +/-1 are the two constants. Others are order variables.
    with Solver(name=backend) as sat:
        out=open(str(cnf_path)+'.body','w',newline='\n') if cnf_path else None
        def add(c):
            nonlocal nc
            sat.add_clause(c)
            nc+=1
            if out:out.write(' '.join(map(str,c))+' 0\n')
        add([1])
        for x in dom:
            d=[dist(x,y) for y in pinX]
            fixed={}
            for i,j in it.combinations_with_replacement(range(n+1),2):
                if not force and i!=j:continue
                # For a binary endpoint pair the detour is twice the distance
                # off its box. Zero slack forces the common coordinates.
                slack=d[i]+d[j]-dist(pinY[i],pinY[j])
                if slack<0:add([])
                if slack<=1:
                    for r,(b,c) in enumerate(zip(pinY[i],pinY[j])):
                        if b==c:
                            if r in fixed and fixed[r]!=b:add([])
                            fixed[r]=b
            row=[]
            for r,(_,b) in enumerate(neg):
                if r in fixed: row.extend([1 if fixed[r] else -1]*b)
                elif reduced:
                    nv+=1
                    row.extend([nv]*b)
                else:
                    for t in range(b):
                        nv+=1
                        row.append(nv)
                        if t:add([-nv,nv-1])
            dom[x]=tuple(row)
        def capacity(x,y,d):
            nonlocal nv
            if d>=len(dom[x]):return
            D=[]
            for a,b in zip(dom[x],dom[y]):
                if a==b:continue
                if a==-b:d-=1
                elif abs(a)==1:D.append(b if a<0 else -b)
                elif abs(b)==1:D.append(a if b<0 else -a)
                else:
                    nv+=1
                    add([-a,b,nv])
                    add([a,-b,nv])
                    D.append(nv)
            if d<0:add([])
            elif d<len(D):
                if d==0:
                    for t in D:add([-t])
                else:
                    aux=CardEnc.atmost(lits=D,bound=d,top_id=nv,encoding=EncType.seqcounter)
                    nv=aux.nv
                    for c in aux.clauses:add(c)
        edges=0
        for x,y,d in pairs(dom,mode):
            capacity(x,y,d)
            edges+=1
            if nv>max_variables or now()-start>timeout:
                if out:out.close()
                return dict(stats,status='limit' if nv>max_variables else 'timeout',variables=nv,edges=edges),None
        if pin_pairs and mode!='subset':
            for x in dom:
                for y in pinX:capacity(x,y,dist(x,y))
        if out:
            out.close()
            with open(cnf_path,'w',newline='\n') as f:
                f.write(f'p cnf {nv} {nc}\n')
                with open(out.name) as body:
                    for block in iter(lambda:body.read(1048576),''):f.write(block)
            Path(out.name).unlink()
        stats.update(variables=nv,clauses=nc,edges=edges)
        # Glucose supports asynchronous interrupts. For other solvers the caller
        # also runs each experiment with a hard process timeout.
        budget=timeout-(now()-start)
        if budget<=0:return dict(stats,status='timeout'),None
        timer=Timer(budget,sat.interrupt) if backend.startswith(('g','m')) else None
        if timer:timer.start()
        try:
            sat.conf_budget(max(1000,int(100000*budget)))
            ok=sat.solve_limited(expect_interrupt=bool(timer))
        finally:
            if timer:timer.cancel()
        stats.update(seconds=round(now()-start,4),status=('timeout' if ok is None else 'SAT' if ok else 'UNSAT'))
        if not ok:return stats,None
        truth=set(sat.get_model())
        table=[]
        for x,row in dom.items():
            w=[]
            i=0
            for _,b in neg:
                w.append(sum(t in truth for t in row[i:i+b]))
                i+=b
            table.append([x,w])
    cert=dict(n=n,vector=list(v),k=k,mode=mode,reduced=reduced,table=table)
    if table_path:
        Path(table_path).write_bytes(gzip.compress(json.dumps(cert,separators=(',',':')).encode(),mtime=0))
    return stats,cert
