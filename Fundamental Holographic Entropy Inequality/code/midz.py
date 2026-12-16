"""Look for odd dilates of the four-star constraint. Exploratory only."""
import sys,z3,time,json
from itertools import combinations,product
from pathlib import Path
from interval_check import *
def trial(name='T8',k1=None,axes='core',dur=20):
    v=json.loads(Path('records/'+name+'.json').read_text())
    n,L,R=unpack(v)
    L=[(S,b) for S,b in L if 0 in S]
    R=[(S,b) for S,b in R if 0 in S]
    def perm(c):return (c[3],c[1],c[2],c[0])
    def reg(S):return ''.join('ABCDEFGH'[i] for i in sorted(S-{0,7}))
    core=[perm(u) for u in json.loads(Path('certificates/tetra26.json').read_text())]
    X=[];sched=[]
    for x in product(*((0,b) for S,b in L)):
        if any(x[i] and not x[j] and S<T for i,(S,a) in enumerate(L) for j,(T,b) in enumerate(L)):continue
        c=tuple(sum(a for (s,b),a in zip(L,x) if reg(s)==d) for d in LEFT)
        if axes in ('core','stars') and any(c[:3]):continue
        if axes=='core' and c[3:] not in core:continue
        X.append(x);sched.append(c)
    t=time.monotonic()
    s=z3.Solver()
    s.set(timeout=dur*1000)
    if k1 is None:
        h=z3.Int('h')
        s.add(h>=0)
        k=2*h+1
    else:k=k1
    Y=[]
    by={}
    for i,x in enumerate(X):
        y=[z3.Int(f'y{i}_{j}') for j in range(len(R))]
        for z,(T,b) in zip(y,R):s.add(z>=0,z<=b*k)
        s.add(sum(y)==sum(x)*k)
        for b in range(1,n):
            s.add(sum(a for a,(S,w) in zip(y,R) if b in S)>=sum(a for a,(S,w) in zip(x,L) if b in S)*k)
        for j,a in enumerate(x):
            if not a:continue
            x1=x[:j]+(0,)+x[j+1:]
            if x1 in by:
                for z,w in zip(by[x1],y):s.add(z<=w)
        Y.append(y);by[x]=y
    if axes=='core':
        for i,j in combinations(range(len(X)),2):
            if le(X[i],X[j]):
                for z,w in zip(Y[i],Y[j]):s.add(z<=w)
    print(name,axes,k1,len(X),len(R),round(time.monotonic()-t,3),flush=True)
    r=s.check()
    print('result',r,round(time.monotonic()-t,3),flush=True)
    if r==z3.sat:
        m=s.model();ks=k1 or m.eval(k).as_long()
        print('k',ks,flush=True)
        Path(f'tmp/odd_{name}_{axes}_{ks}.json').write_text(json.dumps(dict(X=X,Z=[[m.eval(y).as_long() for y in z] for z in Y],k=ks)))
    return r
if __name__=='__main__':
    for a in ['core','stars','all']:
        r=trial('T8',3,a)
        if r==z3.unsat:
            r=trial('T8',None,a,35)
            if r==z3.unsat:break
