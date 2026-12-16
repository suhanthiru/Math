"""SAT discovery with lazy exact separation. All verdicts need a separate replay."""
from array import array
import ctypes as C
import time,sys,json,os,argparse
from pathlib import Path
from pysat.solvers import Solver
from split import rows

def lib(name):
    dll=C.CDLL(str(Path(name+('.dll' if os.name=='nt' else '.so')).resolve()))
    v=C.c_void_p
    t=C.c_char_p
    n=C.c_size_t
    i=C.c_int32
    for fn,rt,at in [('start',v,[t,i,i,i]),('initiate',None,[v,t,n]),('refine',i,[v,v,n,n]),
                     ('read_clauses',v,[v,v]),('save',None,[v,t]),('destroy',None,[v])]:
        f=getattr(dll,fn); f.argtypes=at; f.restype=rt
    return dll

def push(dll,e,s):
    info=(C.c_int32*5)()
    ptr=dll.read_clauses(e,info)
    if info[0]:
        raw=array('i')
        raw.frombytes(C.string_at(ptr,4*info[0]))
        v=raw.tolist()
        a=0
        while a<len(v):
            b=v.index(0,a)
            s.add_clause(v[a:b])
            a=b+1
    return list(info)

def solve(code,args,dll):
    out=Path(args.out)
    out.mkdir(exist_ok=True,parents=True)
    prefix=code if code.startswith('T') else ','.join(rows(code))
    name=out/(code+'.json')
    seq=[]
    cuts=array('q')
    if args.menu:
        for folder in args.menu.split(';'):
            if folder=='paired':
                p=[(0,1),(0,6),(7,5),(8,4)]
                prefix=','.join(''.join(map(str,l)) for l in p)
                seq=json.loads(Path('../baseline/tenpaired.json').read_text())
            else:
                file=Path(folder)
                if file.is_dir():
                    file=file/(code+'.json')
                    if not file.exists():file=file.with_suffix('.trial')
                if file.exists():
                    d=json.loads(file.read_text())
                    if not code.startswith('T') and d['prefix']!=[list(map(int,s)) for s in prefix.split(',')]:raise ValueError(file)
                    seq.extend(d['menu'])
                    if args.resume_cuts:
                        for i,terms in d.get('cuts',[]):
                            cuts.extend([i,len(terms)])
                            for xyz in terms:
                                cuts.extend(xyz)
    start=time.perf_counter()
    def dt():return time.perf_counter()-start
    e=dll.start(prefix.encode(),args.policy,args.mode,args.batch)
    reason='steps'
    try:
        with Solver(name=args.solver) as s:
            dll.initiate(e,' '.join(seq).encode(),args.init if args.batch else 0)
            if cuts:
                dll.seedcuts.argtypes=[C.c_void_p,C.c_void_p,C.c_size_t]
                dll.seedcuts.restype=None
                dll.seedcuts(e,*cuts.buffer_info())
            info=push(dll,e,s)
            ts=0
            for epoch in range(args.epochs):
                if args.verbose and (epoch<3 or epoch%args.verbose==0):
                    print(code,epoch,info,s.nof_clauses(),s.accum_stats()['conflicts'],round(ts,4),round(dt(),4),flush=True)
                if dt()>args.seconds:
                    reason='time';break
                if args.conflicts:
                    s.conf_budget(args.conflicts)
                t=dt()
                r=s.solve_limited() if args.conflicts else s.solve()
                ts+=dt()-t
                if r is None:
                    reason='limit';break
                if not r:
                    reason='unsat'
                    break
                m=s.get_model()
                if not m or len(m)<info[1]-1:raise ValueError(('model',len(m),info))
                a=array('i',[0]);a.extend(m)
                answer=dll.refine(e,*a.buffer_info(),args.cut)
                if answer<0:
                    reason='feasible' if answer==-1 else 'no_hit';break
                info=push(dll,e,s)
            print(code,reason,epoch,info,s.nof_clauses(),s.accum_stats()['conflicts'],round(ts,4),round(dt(),4),flush=True)
            if reason=='unsat' or args.keep:
                dll.save(e,str(name if reason=='unsat' else name.with_suffix('.trial')).encode())
            return reason
    finally:
        dll.destroy(e)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("codes",nargs="+")
    p.add_argument("--out",default="hyp")
    p.add_argument("--batch",type=int,default=5)
    p.add_argument("--init",type=int,default=16)
    p.add_argument("--epochs",type=int,default=2500)
    p.add_argument("--cut",type=int,default=12)
    p.add_argument("--keep",action="store_true")
    p.add_argument("--seconds",type=int,default=90)
    p.add_argument("--conflicts",type=int,default=80000)
    p.add_argument("--policy",type=int,default=2)
    p.add_argument("--lib",default='engine')
    p.add_argument("--solver",default='cd19')
    p.add_argument("--mode",type=int,default=3)
    p.add_argument("--menu")
    p.add_argument("--resume-cuts",action='store_true',help="Load the arithmetic cuts from the menu files too.")
    p.add_argument("-v","--verbose",type=int,default=0)
    args=p.parse_args()
    dll=lib(args.lib)
    for code in args.codes:solve(code,args,dll)
if __name__=='__main__':main()
