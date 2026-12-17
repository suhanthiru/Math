"""Full binary recovery at a type-480 line, two high quotient directions.
Reads every successful or deferred profile. A full replay requires the
quotient table plus the lower bounds in the binary working note.
"""
from pathlib import Path
import argparse,ast,hashlib,os,subprocess,tempfile,re,json,contextlib,io
from collections import Counter
from boundcert import report,fields,lines,sha,JOBS,R
from distcert import LABELS,TASKS
from upper import verify
from geo import rank
import crosslift
K='dist480two'
L=(1,16,17)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def summary(log,tasks,output):
    data=lines(log)
    assert all(x.startswith(('high ','case ','total '))or x[0].isdigit()for x in data)
    assert [x for x in data if x.startswith('high ')]==['high 0 count 1','high 1 count 8','high 2 count 101']
    assert data[-1].startswith('total ')
    rows=[list(map(int,x.split()))for x in data if x[0].isdigit()]
    assert len(rows)==len(tasks)
    points={};total=leaves=visited=0
    keys=sorted(tasks)
    with output.open('r',encoding='ascii')as stream:
        for z,r in zip(keys,rows):
            i,m,n,c,e,k,g,b=r
            assert (i,m)==z and 0<=e<=n<=50000000 and b==0 and c>=k==g>=0
            visited+=n;leaves+=c
            assert k or tasks[z]is None
            if k:points[i,m]=k
            first=None
            for _ in range(k):
                v=list(map(int,next(stream).split()));assert len(v)==57
                s=list(zip(v[::3],v[1::3],v[2::3]))
                assert all(0<x<512 for x in v)
                t=tuple(v[::3])
                assert len(set(t))==19 and t==tuple(sorted(t)) and all(a&17==0 for a in t)
                assert sum(min(rank(x^a)for x in [0,*L])>=2 for a in t)==2
                if first is None:first=t
                assert first==t
                if tasks[z]is not None:assert first==tasks[z]
                assert len(verify(s,L))==19
            total+=k
        assert not stream.read()
    assert data[-1]==f'total {total}'
    return dict(profiles=len(rows),total=total,hits=len(points),nodes=visited,leaves=leaves,
                positive=[[i,m,k]for(i,m),k in sorted(points.items())],
                transcript=sha(data),data=digest(output))
def analyze(d,act,cross):
    JOBS[K]=TASKS[K]
    result,op=report(K,d,allow_success=True)
    positive=lines(d/(K+'.sat'))
    req={}
    for s in positive:
        i,j,m=fields(s,3)
        t=ast.literal_eval(s.split(maxsplit=3)[3])
        assert len(t)==19 and len(verify(t,L))==19
        req[i,m]=tuple(sorted(a for a,b,c in t))
    result['sat']=sha(positive)
    for s in op:
        i,j,m=fields(s,3);req[i,m]=None
    assert len(req)==len(op)+len(positive)
    names=[d/(K+'.'+e)for e in ['tasks','completed','trials','restored']]
    tasks,completed,log,lift=names
    data=''.join(f'{i} 0 {m}\n'for i,m in sorted(req))
    if act:
        tasks.write_bytes(data.encode('ascii'))
        act('distall',[LABELS,tasks,50000000,completed],log)
    assert tasks.read_bytes()==data.encode('ascii')
    u=result['all']=summary(log,req,completed)
    print('First pass',dict(result['summary']),flush=True)
    print('Completed profiles',{k:v for k,v in u.items()if k!='positive'},flush=True)
    if act:act('lift19',[1,16,completed],lift)
    final=lines(lift)
    assert final and all(x.startswith(('progress Counts','final Counts'))for x in final)
    assert final[-1].startswith('final Counts')
    counts=dict((k,int(v))for k,v in re.findall(r'(\w+): (\d+)',final[-1]))
    assert counts['hits']==0 and counts['profiles']==u['total'] and counts['lifts']==counts['second']*3
    result['restore']=counts
    print('Full lifts',counts,flush=True)
    if cross:
        c=crosslift.check(completed,L)
        for k in ('profiles','first','second','lifts'):assert c[k]==counts[k]
    return result
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workers',type=int,default=1)
    m=p.add_mutually_exclusive_group();m.add_argument('--collect',action='store_true');m.add_argument('--replay',action='store_true')
    p.add_argument('--cross',action='store_true');a=p.parse_args();assert 1<=a.workers<=12
    with tempfile.TemporaryDirectory(prefix='d48_',dir=R)as tmp:
        t=Path(tmp);d=t if a.replay else R
        def run(name,args,log):
            exe=t/(name+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Awarnings','-O','-C','target-cpu=native',str(R/(name+'.rs')),'-o',str(exe)],cwd=t,check=True)
            with log.open('wb')as fp:subprocess.run([str(exe),*map(str,args)],cwd=d,check=True,stdout=fp)
        if a.replay:
            src,labels,start,end,tail,filters,width,limit=TASKS[K]
            run(src,[labels,start,end,a.workers,tail,filters,width,limit,K],t/'replay.log')
        path=R/'proofs'/(K+'.json')
        rec=analyze(d,run if a.replay or a.collect else None,a.cross)
        if a.collect:path.write_text(json.dumps(rec,indent=1)+'\n',encoding='ascii')
        assert json.loads(json.dumps(rec))==json.loads(path.read_text())
    print('Verified',K,flush=True)
if __name__=='__main__':main()
