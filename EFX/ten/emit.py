"""Untrusted extractor. Replace SAT oracles by explicitly hinted unit proofs."""
from pathlib import Path
from collections import defaultdict,Counter
import subprocess,json,gzip,time,sys,os,argparse,tempfile
from check_terminal import read_terminal,facts,challenger
from check_sat import Formula,I,Solver
from audit_terminal import signature
tempfile.tempdir=str(Path('.').resolve())

def symbol(i,a,b):
    assert a!=b and a&b==0
    if a<b:return -symbol(i,b,a)
    return ((i+1)<<20)+(a<<10)+b

class Clauses:
    def __init__(self):
        self.cs=[];self.src=[];self.tag='F'
    def add_clause(self,c):
        if 1 in c:return
        q=tuple(dict.fromkeys(c))
        if any(-x in q for x in q):return
        self.cs.append(q)
        if self.tag=='A' and len(q)!=len(c):
            self.src.append(('count',Counter(c)))
        else:self.src.append(self.tag)
def build(d):
    s=Clauses()
    f=Formula(s,[[] for _ in I])
    facts(f,d['base'],d['order'],d['tags'],d['rule'])
    for w in d['menu']:
        s.tag=('menu',w)
        challenger(f,d['base'],d['rule'],w)
    for cut in d['cuts']:
        s.tag=('cut',cut)
        f.cut(cut)
    s.tag='A';f.axioms(d['mode'])
    return s,f

def drup(cnf,n,backend,limit):
    with Solver(name=backend,with_proof=True) as s:
        s.append_formula(cnf)
        if limit:
            s.conf_budget(limit);r=s.solve_limited()
        else:r=s.solve()
        if r is not False:raise RuntimeError(('no refutation',r))
        cert=s.get_proof()
    raw=[f'{n} {len(cnf)}']
    raw.extend(' '.join(map(str,c))+' 0' for c in cnf)
    raw.extend(cert)
    cmd=Path(os.environ.get('EFX_TRACE','trace.exe' if os.name=='nt' else 'trace')).resolve()
    proc=subprocess.run([str(cmd)],input=('\n'.join(raw)+'\n').encode('ascii'),capture_output=True)
    if proc.returncode:raise ValueError(proc.stderr.decode(errors='replace')[:500])
    return [list(map(int,line.split())) for line in proc.stdout.splitlines()]

def compact_lines(cnf,f,steps):
    gates={v:i+2 for i,v in enumerate(getattr(f,'orders',{}).values())}
    def atom(l):
        if l<0:return -atom(-l)
        if l in gates:return gates[l]
        assert l>=2
        return symbol(*f.variables[l])
    lines=[]
    rename={}
    for row in steps:
        k=row[0]
        if len(row)>1:
            b=row.index(0)
            r=['R',[atom(z) for z in row[1:b]],[rename[h] for h in row[b+1:]]]
        else:
            source=cnf.src[k-1]; c=cnf.cs[k-1]
            if source=='F':
                r=['F',[atom(z) for z in c]]
            elif source[0]=='menu':
                gate=[gates[-z] for z in c if -z in gates]
                r=['M',source[1],gate[0] if gate else 0]
            else:
                weights=defaultdict(int)
                if source=='A':
                    for z in c:weights[atom(z)]+=1
                elif source[0]=='count':
                    for z,t in source[1].items():weights[atom(z)]+=t
                else:
                    assert source[0]=='cut'
                    i,vs=source[1]
                    for t,x,y in vs:
                        l=-f.gt(i,x,y)
                        if l!=-1:weights[atom(l)]+=t
                z=[atom(x) for x in c]
                assert set(weights)==set(z)
                r=['A',z]
                if any(weights[x]!=1 for x in z):r.append([weights[x] for x in z])
        rename[k]=len(lines);lines.append(r)
    return lines
def compact(d,cnf,f,steps):
    return dict(case=signature(d),order=d['order'],rule=d['rule'],lines=compact_lines(cnf,f,steps))
def emit(path,out,backend='g42',limit=0,validate=False):
    start=time.perf_counter()
    d,_=read_terminal(path)
    assert d['rule'] in (2,7)
    cn,f=build(d)
    n=len(f.variables)
    steps=drup(cn.cs,n,backend,limit)
    data=compact(d,cn,f,steps)
    if validate:
        from verify import leaf
        leaf(data)
    out.mkdir(exist_ok=True,parents=True)
    raw=json.dumps(data,separators=(',',':')).encode('ascii')
    blob=gzip.compress(raw,6,mtime=0)
    dest=out/(data['case']+'.json.gz')
    dest.write_bytes(blob)
    print(path,len(cn.cs),len(steps),dict(Counter(l[0] for l in data['lines'])),len(blob),round(time.perf_counter()-start,2),flush=True)
    return data
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('files',type=Path,nargs='+')
    a.add_argument('--out',default=Path('rup'),type=Path)
    a.add_argument('--solver',default='g42')
    a.add_argument('--limit',type=int,default=0)
    a.add_argument('--verify',action='store_true')
    args=a.parse_args()
    for file in args.files:emit(file,args.out,args.solver,args.limit,args.verify)
