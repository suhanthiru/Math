"""Lower-memory extraction of an ordinary proof file from a large raw search.
Untrusted preprocessing, never imported by a verifier.
"""
import argparse, time, gzip, json, sys, gc, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
from pysat.solvers import Glucose42, Glucose3
import pysolvers
from emit import build, compact
from check_terminal import read_terminal
from verify import check_file, leaf

HERE=Path(__file__).resolve().parent
def extract(input,output,limit,backend,trace):
    t=time.monotonic()
    def log(*args):
        print(round(time.monotonic()-t,2),input,*args,flush=True)
    output.mkdir(exist_ok=True,parents=True)
    scratch=HERE/'local'
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch,prefix='extract-') as name:
        temp=Path(name)
        tempfile.tempdir=str(temp)
        d,_=read_terminal(input)
        log('extracting',len(d['cuts']),'weighted conflicts;',len(d['menu']),'competitors')
        cn,f=build(d)
        n=len(f.variables)
        log('assembled',n,'variables',len(cn.cs),'clauses')
        path=temp/'input'
        with path.open('wb') as logbook:
            logbook.write(f'{n} {len(cn.cs)}\n'.encode())
            for c in cn.cs:
                logbook.write((' '.join(map(str,c))+' 0\n').encode('ascii'))
            with {'g42':Glucose42,'g3':Glucose3}[backend](with_proof=True) as solver:
                solver.append_formula(cn.cs)
                log('solving',backend,solver.nof_clauses(),'clauses after simplification')
                if limit:
                    solver.conf_budget(limit)
                    result=solver.solve_limited()
                else:
                    result=solver.solve()
                log('solver returned',result,solver.accum_stats())
                if result is not False:
                    raise RuntimeError('no proof')
                # Like get_proof(), but avoid reading a large DRUP trace
                # through multiple in-memory Python copies.
                pysolvers.flushpr(solver.prfp)
                solver.prfile.seek(0)
                shutil.copyfileobj(solver.prfile,logbook,length=1048576)
        steps=temp/'steps'
        log('passing',path.stat().st_size,'bytes to',trace.name)
        with path.open('rb') as source,steps.open('wb') as sink:
            subprocess.run([str(trace.resolve())],stdin=source,stdout=sink,check=True)
        log('parsing',steps.stat().st_size,'bytes of hints')
        with steps.open('rb') as fp:
            data=compact(d,cn,f,(list(map(int,line.split())) for line in fp))
        del d,cn,f
        gc.collect()
        log('validating',dict(Counter(row[0] for row in data['lines'])))
        leaf(data)
        draft=temp/'proof.json.gz'
        with draft.open('wb') as raw,gzip.GzipFile(fileobj=raw,filename='',mode='wb',compresslevel=6,mtime=0) as zipped:
            # One allocation, inequality or propagation record at a time.
            header={k:v for k,v in data.items() if k!='lines'}
            zipped.write(json.dumps(header,separators=(',',':')).encode('ascii')[:-1]+b',"lines":[')
            for i,row in enumerate(data['lines']):
                if i:zipped.write(b',')
                zipped.write(json.dumps(row,separators=(',',':')).encode('ascii'))
            zipped.write(b']}')
        out=output/(data['case']+'.json.gz')
        del data
        gc.collect()
        key,c,sha=check_file(draft)
        if key!=input.stem:raise ValueError('wrong label')
        if not out.exists() or out.stat().st_size>draft.stat().st_size:
            draft.replace(out)
        log('PASS',dict(c),sha,'file',out.stat().st_size)
    tempfile.tempdir=str(HERE)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',nargs='+',type=Path)
    p.add_argument('--out',type=Path,default=HERE/'proofs')
    p.add_argument('--limit',type=int,default=1500000)
    p.add_argument('--solver',choices=['g42','g3'],default='g42')
    p.add_argument('--trace',type=Path,default=HERE/'trace_roots.exe')
    a=p.parse_args()
    for path in a.input:
        extract(path,a.out,a.limit,a.solver,a.trace)
