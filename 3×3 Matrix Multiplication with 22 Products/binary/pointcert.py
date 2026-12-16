"""Replay completed branches at a specified point. Never accepts an open leaf.

Record a finished range with --collect. Without this switch, recompile,
regenerate profiles and completions in a temporary project subfolder, and
compare the summaries. Also rerun every deferred profile from that run.
"""
from pathlib import Path
import subprocess as sp
from collections import Counter,defaultdict
import argparse,json,sys,os,tempfile,hashlib,struct
ROOT=Path(__file__).resolve().parent
JOBS={'foura':('wrun',65,78,16,352,96,10000),
      'rowfourb':('rowrun',48,65,16,416,96,16000),
      'rowone':('rowrun',1,2,16,416,16,10000),
      'fasttwo':('fastpoint',3,10,16,416,32,10000),
      'ftlo':('fastpoint',3,6,16,416,32,10000),
      'ftmid':('fastpoint',6,9,16,416,32,10000),
      'rowtwo':('rowrun',3,10,16,416,32,10000),
      'rowthree':('rowrun',16,30,16,416,64,10000),
      'twozero':('sing',0,4,16,416,32,10000),
      'twoone':('sing',0,24,16,416,32,10000),
      'rowzero':('rowrun',0,1,16,416,1,8000)}
FRONT=[1,1,3,11,31,84,204,395,646,861,905,747,468,207,61,13,1]
assert sum(FRONT)==4639
def split(s):return s.split()
def numeric(s,limit=3):return tuple(map(int,s.split(maxsplit=limit)[:limit]))
def sha(lines):return hashlib.sha256(''.join(x+'\n'for x in sorted(lines)).encode('ascii')).hexdigest()

def audit(folder,key,first,stop,width,cutoff,trace,redo=None,singular=False,high=0):
    partial=trace is not None
    count=sum(FRONT[:trace+1])if partial else None
    wanted=set(range(first,stop))if redo is None else set(redo)
    def read(kind):
        data=(folder/(key+'.'+kind)).read_text(encoding='utf-8-sig').splitlines()
        return sorted([x for x in data if int(x.split()[0])in wanted and
                       (kind=='meta'or not partial or int(x.split()[1])<count)])
    w=read('work');op=read('open');sat=read('sat');m=read('meta')
    if partial:
        assert first==0 and stop==1 and width==1 and redo is None
        assert all((int(t.split()[2])>>28).bit_count()<=trace for t in op+sat)
    grouped=defaultdict(list)
    for x in w:grouped[int(x.split()[0])].append(x)
    index={int(t.split()[0]):t.split()for t in m}
    if not partial:assert set(index)==wanted and len(index)==len(m)
    summary={};total=Counter()
    opcounts=Counter(numeric(s,2)for s in op)
    satcounts=Counter(numeric(s,2)for s in sat)
    assert len({numeric(t,3)for t in op})==len(op)
    for i in sorted(wanted):
        rows=sorted(grouped[i],key=lambda s:numeric(s,2))
        if partial:fronts=count;labels=[i,0,0,49];nb=count
        else:
            h,low,fronts,nb,v,orb,u,y=map(int,index[i][2:])
            q=int(index[i][1],16)
            assert h==((q&7).bit_count()*2+high if singular else q.bit_count())
            labels=[i,q,h,low]
            if redo is not None:assert fronts==redo[i]
        assert nb==(fronts+width-1)//width==len(rows)
        stats=Counter()
        for j,line in enumerate(rows):
            a=line.split();assert len(a)==17
            assert numeric(line,2)==(i,j)
            pref,pot,active,val,orbit=map(int,a[2:7])
            if redo is None:assert 0<=val<=active<=pot and val<=orbit
            else:assert val==min(width,fronts-j*width)
            c1,c2,c3,nodes,un,yes,lists=map(int,a[8:15])
            assert c1+c2+c3<=val and 0<=yes<=un+lists
            assert (cutoff+1)*un+(val-un)<=nodes<=(cutoff+1)*val
            assert opcounts[i,j]==un and satcounts[i,j]==lists
            stats.update(profiles=val,orbit=orbit,nodes=nodes,deferred=un,completions=lists)
        if not partial:assert (v,orb,u,y)==tuple(stats[x]for x in ('profiles','orbit','deferred','completions'))
        summary[str(i)]=[labels,fronts,nb,dict(stats),sha(rows)]
        total.update(stats)
    assert total['deferred']==len(op) and total['completions']==len(sat)
    return dict(seeds=summary,totals=dict(total),work=sha(w),open=sha(op),sat=sha(sat)),op,sat

def main():
    if not __debug__:raise RuntimeError('enable assertions')
    p=argparse.ArgumentParser()
    p.add_argument('key',choices=JOBS)
    p.add_argument('--collect',action='store_true')
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--trace-at-most',type=int)
    p.add_argument('--start',type=int)
    p.add_argument('--end',type=int)
    args=p.parse_args()
    key=args.key;trace=args.trace_at_most;workers=args.workers
    assert 1<=workers<=12
    src,lo,hi,tail,filters,width,limit=JOBS[key]
    singular=src=='sing'
    point=17 if singular else 273
    begin=[int(key=='twoone'),1]if singular else[]
    first=lo if args.start is None else args.start
    stop=hi if args.end is None else args.end
    assert lo<=first<stop<=hi
    if trace is not None:assert 0<=trace<len(FRONT)and key=='rowzero'
    label=key+(f'-{first}-{stop}'if(first,stop)!=(lo,hi)else'')+(f'-t{trace}'if trace is not None else'')
    path=ROOT/'proofs'/(label+'.json')
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='pointproof_')as w:
        d=Path(w);compiled={}
        def run(*cmd):
            print('Running',Path(cmd[0]).name,*map(str,cmd[1:]),flush=True)
            sp.run(list(map(str,cmd)),cwd=d,check=True)
        def build(s):
            if s not in compiled:
                exe=d/(s+('.exe'if os.name=='nt'else''))
                run('rustc','--edition','2021','-Awarnings','-O','-C','target-cpu=native',ROOT/(s+'.rs'),'-o',exe)
                compiled[s]=exe
            return compiled[s]
        if not args.collect:
            run(build(src),*begin,first,stop,workers,tail,filters,width,limit,key, *([]if trace is None else['--trace-at-most',trace]))
        a,op,sol=audit(ROOT if args.collect else d,key,first,stop,width,limit,trace,singular=singular,high=int(key=='twoone'))
        print('First pass',a['totals'],flush=True)
        result={'key':label,'initial':a}
        if op:
            (d/'retry.txt').write_text('\n'.join(op)+'\n',encoding='ascii')
            run(build(src),*begin,first,stop,workers,tail,filters,4,30000000,'delayed','--redo','retry.txt')
            jobs=Counter(int(l.split()[0])for l in op)
            b,left,x=audit(d,'delayed',first,stop,4,30000000,None,jobs,singular,int(key=='twoone'))
            assert not left and b['totals']['profiles']==len(op)
            print('Second pass',b['totals'],flush=True)
            result['delayed']=b
            sol+=x
        if sol:
            from tangent import restorations
            chunks=[]
            for k,l in enumerate(sorted(sol)):
                v=list(map(int,split(l)[3:]));assert len(v)==63
                chunks.append(struct.pack('<64H',point,*v))
            raw=b''.join(sorted(chunks));f=d/'solutions.bin'
            f.write_bytes(raw)
            out=sp.check_output([str(build('tan')),str(f)],cwd=d,text=True).strip()
            assert out==f'points {{{point}: {len(sol)}}} hits 0',out
            result['binary_records']=[len(sol),hashlib.sha256(raw).hexdigest()]
            print(out,flush=True)
            for k,row in enumerate(struct.iter_unpack('<64H',raw)):
                s=list(zip(row[1::3],row[2::3],row[3::3]))
                assert not any(restorations(s,point)),k
        if args.collect:
            path.write_text(json.dumps(result,indent=2)+'\n',encoding='ascii')
            print('Collected',path)
        else:
            assert result==json.loads(path.read_text())
            print('Full replay matched',path)
if __name__=='__main__':main()
