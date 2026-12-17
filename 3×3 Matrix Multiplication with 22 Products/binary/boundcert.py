"""Proof runs at classes 474 and 491. Rebuilds into this project with --replay.

Class 491 uses the already proved lower bounds at 467,468,477. Its doubles
and distinct parts form a disjoint cover. Only the two together prove a
lower bound. The alternate distinct run pure491 uses the original, weaker
capacities. The class-474 proof is independent of the class-468 upgrade.
"""
from pathlib import Path
from collections import Counter,defaultdict
import argparse,hashlib,json,os,subprocess,tempfile,sys
from upper import verify
from geo import tab,span
R=Path(__file__).resolve().parent
JOBS={
    # src,labels,first,last,tail,filters,width,limit
    'doubles491':('rowcampaign','491,409,400,241,467,477,468',1,10,16,384,128,12000),
    'rows491':('rowcampaign','491,409,400,241,467,477,468',0,1,17,416,16,20000),
    'pure491':('campaign','491,409,400,241',0,1,17,320,4,3000),
    'c474':('rowcampaign','474,210,240,241,363,400,409',0,314,17,384,96,12000)}
def lines(p):
    return [s.strip() for s in p.read_text(encoding='utf-8-sig').splitlines()if s.strip()]
def fields(s,n=2):
    return tuple(map(int,s.split(maxsplit=n)[:n]))
def sha(rows):
    return hashlib.sha256((''.join(s+'\n'for s in sorted(rows))).encode('ascii')).hexdigest()
def report(key,d,*,allow_success=False):
    source,ids,first,end,tail,filters,width,limit=JOBS[key]
    stem=lambda ext:lines(d/(key+'.'+ext))
    heads=sorted(stem('meta'),key=lambda s:fields(s,1))
    assert [fields(x,1)[0]for x in heads]==list(range(first,end))
    data=defaultdict(list)
    for s in stem('work'):data[fields(s,1)[0]].append(s)
    assert set(data)<=set(range(first,end))
    positive=stem('sat')
    assert allow_success or not positive,'positive quotient, inspect before using this claim'
    pos=Counter(fields(x)for x in positive)
    op=stem('open')
    oc=Counter(fields(x) for x in op)
    parsed=[fields(x,3) for x in op+positive]
    assert len({(i,m)for i,j,m in parsed})==len(parsed)
    stats=Counter();record=[]
    for line in heads:
        i,c,fronts,blocks,left,right,pref,pot,valid,orbit,check=line.split()
        i=int(i)
        assert (int(fronts)+width-1)//width==int(blocks)==int(right)==len(data[i])
        assert int(left)==0
        if key=='doubles491':assert int(c)>0
        if key in ('pure491','rows491'):assert int(c)==0
        rows=sorted(data[i],key=fields)
        counts=Counter()
        for j,r in enumerate(rows):
            assert fields(r)==(i,j)
            a=r.split();assert len(a)==12
            v,w,x,y,z=map(int,a[2:7])
            n,t,s=map(int,a[8:11])
            assert 0<=y<=x<=w and y<=z and 0<=t<=y and t==oc[i,j] and s==pos[i,j] and t+s<=y
            assert (limit+1)*t+y-t<=n<=(limit+1)*y
            counts.update(prefixes=v,potential=w,profiles=y,orbit=z,nodes=n,deferred=t)
            if allow_success:counts['success']+=s
            counts['xor']^=int(a[7],16)
        assert tuple(counts[k]for k in ['prefixes','potential','profiles','orbit'])==tuple(map(int,[pref,pot,valid,orbit]))
        assert counts.pop('xor',0)==int(check,16)
        stats.update(counts)
        record.append([line,counts['nodes'],counts['deferred'],sha(rows)])
    assert stats['deferred']==len(op) and stats['success']==len(positive)
    return dict(settings=JOBS[key],summary=stats,batches=record,open=sha(op)),op

def closed(profiles,log,output):
    assert not lines(output)
    z=lines(log);assert z[-1]=='total 0' and len(z)==len(profiles)+1
    a=[list(map(int,x.split()))for x in z[:-1]]
    assert [r[:2]for r in a]==sorted([[int(l.split()[0]),int(l.split()[2])]for l in profiles])
    assert all(len(r)==8 and r[2]<=50000000 and r[3]==0 and r[5:]==[0,0,0]for r in a)
    return [len(a),sum(r[2]for r in a),max(r[2]for r in a),sha(z)]

def main():
    assert __debug__
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('key',choices=JOBS)
    p.add_argument('--workers',type=int,default=1)
    modes=p.add_mutually_exclusive_group()
    modes.add_argument('--collect',action='store_true')
    modes.add_argument('--replay',action='store_true')
    a=p.parse_args();assert 1<=a.workers<=16
    key=a.key
    source,ids,first,end,tail,filters,width,limit=JOBS[key]
    archive=R/'proofs'/(key+'.json')
    with tempfile.TemporaryDirectory(dir=R,prefix='bound_')as tmp:
        folder=Path(tmp)
        def run(stem,args,filename):
            exe=folder/(stem+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','-Awarnings','-O','--edition','2021','-C','target-cpu=native',str(R/(stem+'.rs')),'-o',str(exe)],cwd=folder,check=True)
            print('Replaying',stem,*args,flush=True)
            with filename.open('wb')as out:
                subprocess.run(list(map(str,[exe,*args])),cwd=folder,stdout=out,check=True)
        if a.replay:
            # For the last piece, request an arbitrarily large endpoint.
            # Newly admitted buckets cause a failure in report().
            stop=end if key in ('pure491','rows491')else 1000000
            run(source,[ids,first,stop,a.workers,tail,filters,width,limit,key],folder/'pass.log')
            d=folder
        else:d=R
        rec,op=report(key,d)
        print(key,rec['summary'],flush=True)
        if op:
            output,log=d/(key+'.late'),d/(key+'.closed')
            if a.replay or a.collect:
                run('rowall'if source=='rowcampaign'else'allsol',[ids,d/(key+'.open'),50000000,output],log)
            rec['delayed']=closed(op,log,output)
            print('Deferred all closed',rec['delayed'][:3],flush=True)
        if key in ('rows491','pure491','doubles491'):
            terms=json.loads((R/'quotient_uppers'/'491.json').read_text(encoding='utf-8-sig'))
            assert len(terms)==21
            assert len(verify(terms,span(list(tab())[491][2])))==21
        if a.collect:
            archive.write_text(json.dumps(rec,indent=1)+'\n',encoding='ascii')
        assert json.loads(json.dumps(rec))==json.loads(archive.read_text())
        print('Fresh run matched'if a.replay else'Archived run audited')
if __name__=='__main__':
    if not __debug__:raise ValueError('Enable assertions')
    main()

