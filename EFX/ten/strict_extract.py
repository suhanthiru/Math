"""Untrusted discovery to strict replay. No change to unrestricted certificates."""
import argparse,time,json,gzip,tempfile,sys,os,gc,shutil,subprocess,hashlib
from pathlib import Path
from collections import Counter
from pysat.solvers import Glucose42, Glucose3
import pysolvers
import verify,derive,emit,factor,strict_check
from check_terminal import read_terminal
from check_sat import I,G,subsets,require
from strict_check import orders

HERE=Path(__file__).resolve().parent
tempfile.tempdir=str(HERE/'local')

def challenger(f,x,rule,owners):
    floors=int(owners[10:],16) if len(owners)>10 else 0
    owners=owners[:10]
    y=[sum(1<<g for g in G if owners[g]==str(i)) for i in I]
    c=[]
    if rule!=7:
        changed=[i for i in I if x[i]!=y[i]]
        require(changed,'ineffective partial challenger')
        if rule==0 or rule==1 and changed[0]==0:changed=changed[:1]
        if rule>=3 and len(changed)>1:changed=[i for i in changed if i!=rule-3]
        c.extend(f.gt(i,x[i],y[i]) for i in changed)
    for i in I:
        threshold=y[i]
        if floors&(1<<i):
            require(x[i]!=y[i],'redundant projection')
            c.append(f.gt(i,x[i],y[i]))
            threshold=x[i]
        for j in I:
            if i!=j:
                for h in subsets[y[j]]:
                    if y[j]^h!=threshold:c.append(f.gt(i,y[j]^h,threshold))
    if rule==7:
        require(x!=y,'ineffective partial challenger')
        for order,gate in f.orders.items():
            i=next(i for i in order if x[i]!=y[i])
            f.add(-gate,f.gt(i,x[i],y[i]),*c)
    else:f.add(*c)

def extract(path,out,limit,backend,rounds):
    start=time.monotonic()
    def log(*args):print(path.stem,round(time.monotonic()-start,2),*args,flush=True)
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=HERE/'local',prefix='strict-') as workspace:
        temp=Path(workspace)
        d,_=read_terminal(path)
        assert d['rule'] in (2,7)
        emit.challenger=challenger
        cn,f=emit.build(d)
        n=len(f.variables)
        log('inputs',len(cn.cs),n)
        raw=temp/'input'
        with raw.open('wb') as writer:
            writer.write(f'{n} {len(cn.cs)}\n'.encode())
            for c in cn.cs:
                writer.write((' '.join(map(str,c))+' 0\n').encode('ascii'))
            with {'g42':Glucose42,'g3':Glucose3}[backend](with_proof=True) as solver:
                solver.append_formula(cn.cs)
                if limit:
                    solver.conf_budget(limit)
                    result=solver.solve_limited()
                else:result=solver.solve()
                log('solver',result,solver.accum_stats())
                if result is not False:return False
                pysolvers.flushpr(solver.prfp)
                solver.prfile.seek(0)
                shutil.copyfileobj(solver.prfile,writer,length=1048576)
        steps=temp/'steps'
        trace=HERE/('trace_roots.exe' if os.name=='nt' else 'trace_roots')
        with raw.open('rb') as source,steps.open('wb') as sink:
            subprocess.run([str(trace)],stdin=source,stdout=sink,check=True)
        with steps.open('rb') as fp:
            data=emit.compact(d,cn,f,(list(map(int,line.split())) for line in fp))
        del d,cn,f
        gc.collect()
        log('combined',len(data['lines']))
        strict_check.verify(data,header=verify.state)
        factor.menu=strict_check.priority_clause
        for trial in range(rounds):
            compact=factor.reduce_proof(data,True,False)
            if len(compact['lines'])>=len(data['lines']):break
            data=compact
            log('shorter',len(data['lines']))
        derive.menu=strict_check.priority_clause
        obj,_=derive.expand(data)
        del data
        gc.collect()
        stats=strict_check.verify(obj)
        draft=temp/'result.json.gz'
        buf=json.dumps(obj,separators=(',',':')).encode('ascii')
        log('plain',len(obj['lines']),dict(stats))
        draft.write_bytes(gzip.compress(buf,6,mtime=0))
        key=obj['case']
        if key!=path.stem:raise ValueError('wrong label')
        dest=out/(key+'.json.gz')
        if not dest.exists() or dest.stat().st_size>draft.stat().st_size:
            draft.replace(dest)
        log('PASS',dest.stat().st_size,hashlib.sha256(dest.read_bytes()).hexdigest())
        return True
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='*',type=Path)
    p.add_argument('--out',type=Path,default=HERE/'strict')
    p.add_argument('--solver',choices=['g3','g42'],default='g42')
    p.add_argument('--limit',type=int,default=200000)
    p.add_argument('--rounds',type=int,default=2)
    a=p.parse_args()
    files=a.files or sorted((HERE/'local/lex11').glob('T*.json'),key=lambda k:k.stat().st_size)
    for path in files:
        if a.files or not (a.out/(path.stem+'.json.gz')).exists():
            if not extract(path,a.out,a.limit,a.solver,a.rounds):print('No proof',path)
            gc.collect()
