"""Divide a terminal search by priority, sharing all globally valid competitors and cuts.
The saved proof input contains no restrictions to the priority branches.
Each output still needs emit.py and the independent checkers.
"""
from hybrid import lib,push
from pysat.solvers import Solver
from pathlib import Path
from itertools import permutations
from array import array
import argparse,ctypes,json,sys,time

def branches():
    for p in permutations(range(4)):
        yield ''.join(map(str,p)),[ (2+i*(i-1)//2+j)*(1 if p.index(i)<p.index(j) else -1)
                           for i in range(4) for j in range(i)]

def startup(a):
    h=lib(a.lib)
    h.seedcuts.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_size_t]
    h.seedcuts.restype=None
    h.live=h.start(a.code.encode(),56+a.sort,a.mode,a.batch)
    menus=[]; q=array('q')
    for folder in a.start.split(';'):
        path=Path(folder)/(a.code+'.json')
        if not path.exists():path=path.with_suffix('.trial')
        if not path.exists():continue
        d=json.loads(path.read_text())
        menus.extend(d['menu'])
        for i,terms in d.get('cuts',[]):
            q.extend([i,len(terms)])
            for e in terms:q.extend(e)
    h.initiate(h.live,' '.join(menus).encode(),0)
    if q:h.seedcuts(h.live,*q.buffer_info())
    return h

def main():
    p=argparse.ArgumentParser()
    p.add_argument('code')
    p.add_argument('--start',default='guides;diagP;frontP;circP')
    p.add_argument('--out',default='fold',type=Path)
    p.add_argument('--mode',type=int,default=12291)
    p.add_argument('--sort',type=int,default=4,choices=range(5))
    p.add_argument('--lib',default='engineq')
    p.add_argument('--solver',default='g42')
    p.add_argument('--batch',type=int,default=3)
    p.add_argument('--cut',type=int,default=16)
    p.add_argument('--seconds',type=int,default=4800)
    p.add_argument('--slice',type=int,default=90)
    p.add_argument('--limit',type=int,default=20000)
    p.add_argument('--epochs',type=int,default=100000)
    p.add_argument('--checkpoint',type=int,default=300)
    a=p.parse_args()
    start=time.monotonic()
    a.out.mkdir(exist_ok=True,parents=True)
    remaining=list(branches())
    dll=startup(a); h=dll.live
    def dump(ext):
        path=a.out/(a.code+ext)
        dll.save(h,str(path.with_suffix('.pending')).encode())
        path.with_suffix('.pending').replace(path)
    def elapsed():return round(time.monotonic()-start,3)
    try:
        with Solver(name=a.solver) as s:
            info=push(dll,h,s)
            print('start',len(remaining),info,s.nof_clauses(),elapsed(),flush=True)
            t=tick=elapsed();checkpoint=a.checkpoint
            for it in range(a.epochs):
                if elapsed()>a.seconds:break
                if elapsed()>=checkpoint:
                    dump('.trial')
                    checkpoint=elapsed()+a.checkpoint
                if not remaining:
                    if s.solve() is not False:raise RuntimeError('incomplete cover')
                    dump('.json')
                    print('UNSAT, requires independent replay',a.code,it,info,elapsed(),flush=True)
                    return
                key,order=remaining[0]
                s.conf_budget(a.limit)
                r=s.solve_limited(assumptions=order)
                if r is False:
                    core=s.get_core() or []
                    if not set(core)<=set(order):raise ValueError('bad core')
                    s.add_clause([-x for x in core])
                    remaining=[k for k in remaining if not set(core)<=set(k[1])]
                    print('closed',key,core,'open',len(remaining),it,info,
                        s.accum_stats()['conflicts'],elapsed(),flush=True)
                    tick=elapsed()
                    continue
                if r:
                    model=array('i',[0]);model.extend(s.get_model())
                    n=dll.refine(h,*model.buffer_info(),a.cut)
                    if n<0:
                        print('no new cut',key,n,it,flush=True)
                        break
                    info=push(dll,h,s)
                if elapsed()>tick+a.slice or r is None:
                    print('rotate',key,'open',len(remaining),it,info,
                          s.accum_stats()['conflicts'],elapsed(),flush=True)
                    remaining=remaining[1:]+remaining[:1]
                    tick=elapsed()
            dump('.trial')
            print('remaining',len(remaining),remaining,it,info,elapsed())
    finally:
        dll.destroy(h)

if __name__=='__main__':main()
