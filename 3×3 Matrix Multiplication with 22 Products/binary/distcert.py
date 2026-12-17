"""Certificate at a type-480 line with distinct exterior projections.
Uses the seven-plane closure only to deduce distinctness for a W application.
With --replay, compile and redo every profile, completion and deferred check.
"""
from boundcert import report,closed,JOBS,R,lines
import tempfile,subprocess,argparse,json,sys,os
LABELS='480,210,240,241,363,400,409,467,468,474,477,484'
TASKS={
    'dist480':('distrun',LABELS,0,1,15,416,40,5000),
    'dist480one':('distrun',LABELS,1,9,15,416,40,12000),
    'dist480two':('distrun',LABELS,9,110,15,416,40,12000),
}
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('key',choices=TASKS,nargs='?',default='dist480')
    p.add_argument('--workers',type=int,default=1)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--collect',action='store_true')
    mode.add_argument('--replay',action='store_true')
    a=p.parse_args();key=a.key;
    if key=='dist480two':p.error('this case has positive profiles, use distrestore.py')
    assert 1<=a.workers<=12
    JOBS[key]=TASKS[key]
    src,labels,start,end,tail,filters,width,limit=TASKS[key]
    with tempfile.TemporaryDirectory(dir=R,prefix='distinct_')as t:
        t=type(R)(t)
        def run(name,args,log):
            exe=t/(name+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','-Awarnings','--edition=2021','-C','target-cpu=native','-O',str(R/(name+'.rs')),'-o',str(exe)],check=True,cwd=t)
            with log.open('wb')as fp:
                subprocess.run([str(exe),*map(str,args)],cwd=t,stdout=fp,check=True)
        if a.replay:run(src,[labels,start,end,a.workers,tail,filters,width,limit,key],t/'run.log')
        d=t if a.replay else R
        rec,op=report(key,d)
        print('First pass',rec['summary'],flush=True)
        if op:
            log=d/(key+'.closed');out=d/(key+'.late')
            if a.replay:run('distall',[labels,d/(key+'.open'),50000000,out],log)
            left=lines(log)
            rows=[s for s in left if s.startswith('total ')or s[0].isdigit()]
            assert all(s[0].isdigit()or s.startswith(('total ','case ','high '))for s in left)
            assert [s for s in left if s.startswith('high ')]==['high 0 count 1','high 1 count 8','high 2 count 101']
            red=t/'delayed.txt'
            red.write_text('\n'.join(rows)+'\n',encoding='ascii')
            rec['delayed']=closed(op,red,out)
            print('Second pass',rec['delayed'][:3],flush=True)
        path=R/'proofs'/(key+'.json')
        if a.collect:path.write_text(json.dumps(rec,indent=1)+'\n',encoding='ascii')
        assert json.loads(json.dumps(rec))==json.loads(path.read_text())
    print(key,'replay passed'if a.replay else 'archived results verified')
if __name__=='__main__':main()

