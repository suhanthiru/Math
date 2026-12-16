"""SAT support encoding after local filtering. Discoveries need independent verification."""
import numpy as np, os, time, sys, json, gzip
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from encode import vector,terms
from verify import verify
from threading import Timer

def getvec(row,mode):
    if row.startswith('ju'):return vector(7,Path('records/ju.txt').read_text().splitlines()[int(row[2:])-25])
    if row=='F7':
        return vector(7,next(s.split(': ')[1] for s in open('sources/hip/certificates/inequalities.txt') if s.startswith('F7 (')).strip())
    if row=='5' and mode=='unit':return json.loads(Path('records/five.json').read_text())[-1]['vector']
    return next(q['vector'] for q in json.loads(Path('records/nonunit.json').read_text()) if str(q['row'])==row)

def readarc(row,mode):
    file=Path('tmp')/f'arc_{row}_{mode}.npz'
    with np.load(file) as data:
        return [data[q] for q in ('X','Y','E','S','C','D','cap')]

def solve(row,mode='real',limit=100000,timecap=60,solver='g4',file_out=None,save=False):
    start=time.monotonic()
    v=getvec(row,mode)
    n,L,R=terms(v)
    X,Y,E,S,C,D,cap=readarc(row,mode)
    limit=min(int(cap),limit)
    k=0
    m=len(X)
    mat=[]
    for label in Y.tolist():
        x=0
        for b,(_,c) in zip(label,R):x=x<<c|((1<<b)-1)
        mat.append(x)
    vv=[]
    ids=[]
    clauses=0
    with Solver(name=solver) as sat:
        def add(c):
            nonlocal clauses
            clauses+=1
            sat.add_clause(c)
        for p,c in zip(S.tolist(),C.tolist()):
            if c>limit:
                vv.append([]);ids.append([]);continue
            labels=[mat[w] for w in D[p:p+c].tolist()]
            a=list(range(k+1,k+c+1));k+=c
            vv.append(labels);ids.append(a)
            add(a)
            if c==1:continue
            if c<6:
                for i,b in enumerate(a):
                    for e in a[:i]:add([-b,-e])
            else:
                aux=CardEnc.atmost(lits=a,bound=1,encoding=EncType.seqcounter,top_id=k)
                k=aux.nv
                for cl in aux.clauses:add(cl)
        edges=0
        for x,y,d in E.tolist():
            if not vv[x] or not vv[y]:continue
            edges+=1
            if len(vv[x])<=1 or len(vv[y])<=1:continue  # arc consistency
            if len(vv[x])>len(vv[y]):x,y=y,x
            other=list(zip(vv[y],ids[y]))
            for z,a in zip(vv[x],ids[x]):
                nb=[b for w,b in other if (z^w).bit_count()<=d]
                if len(nb)!=len(other):add([-a]+nb)
            if clauses>6000000 or time.monotonic()-start>timecap:
                print(row,'size/time limit',clauses,edges,flush=True)
                return
        print(row,'encoded',int((C<=limit).sum()),'of',m,'points',edges,'edges',
              k,'vars',clauses,'clauses',round(time.monotonic()-start,2),'s',flush=True)
        if solver.startswith(('g','m')):
            timeout=Timer(timecap,sat.interrupt);timeout.start()
        else:timeout=None
        sat.conf_budget(2000000)
        try:ok=sat.solve_limited(expect_interrupt=bool(timeout))
        finally:
            if timeout:timeout.cancel()
        print(row,mode,limit,'verdict',ok,'time',round(time.monotonic()-start,3),sat.accum_stats(),flush=True)
        if ok and C.max()<=limit:
            model=sat.get_model()
            z=[Y[D[p+next(i for i,b in enumerate(a) if model[b-1]>0)]].tolist() for a,p in zip(ids,S.tolist())]
            cert=dict(n=n,vector=v,k=1,mode=mode,reduced=False,table=list(zip(X.tolist(),z)))
            print(row,'full check',verify(cert),flush=True)
            if save:
                f=Path('certificates')/(file_out or f'list_{row}_{mode}.json.gz')
                f.write_bytes(gzip.compress(json.dumps(cert,separators=(',',':')).encode(),mtime=0))
        return ok

if __name__=='__main__':
    mode,limit,mytime=sys.argv[1:4]
    for s in sys.argv[4:]:
        solve(s,mode,int(limit),int(mytime),save=True)
