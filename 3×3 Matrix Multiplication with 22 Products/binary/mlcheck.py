"""Replay the missing-center plane tests on all paired spaces in types 411 and 413.
Run leafproof.py --replay --prepare-only [--from-table] for the input classification.
"""
from leafproof import ROOT,JOBS,lines,text_hash,digest
import argparse,tempfile,json,os,subprocess
from pathlib import Path
from collections import Counter
COL='spaces bases batches dimension calls raw two roots trials qs seen both final simple leaf choices maxdim'.split()
def check(d,i,dig):
    stem=d/f'ml{i}';n=JOBS[i][0]
    assert stem.with_suffix('.hit').stat().st_size==0
    data=lines(stem.with_suffix('.work'))
    assert len(data)==(n+63)//64
    totals=Counter();dim=0
    for j,line in enumerate(data):
        a=line.split();assert len(a)==22
        h,l,r=map(int,a[:3]);assert (h,l,r)==(i,j*64,min(j*64+64,n))
        assert all(len(u)==16 and int(u,16)>=0 for u in a[-2:])
        v=dict(zip(COL,map(int,a[3:-2]),strict=True))
        assert min(v.values())>=0 and v['spaces']==r-l
        assert v['trials']>=v['bases']>=v['batches'] and v['bases']<=64*v['batches']
        assert v['leaf']>=v['choices']
        assert v['calls']==7*v['qs'] and v['seen']>=v['qs']>=v['batches']
        assert v['seen']>=v['bases']
        assert v['roots']<=v['two']<=v['raw']
        assert v['final']==72*v['both']
        assert v['maxdim']<=24 and 17*v['batches']<=v['dimension']<=v['maxdim']*v['batches']
        dim=max(dim,v.pop('maxdim'));totals.update(v)
    assert totals['spaces']==n and dim==24
    print(i,dict(totals),flush=True)
    return dict(id=i,rank=17,paired=dig,blocks=len(data),settings=[24,64,19,0,0,2],
                sha256=text_hash(data),counts=dict(totals))
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    m=p.add_mutually_exclusive_group();m.add_argument('--replay',action='store_true');m.add_argument('--collect',action='store_true')
    p.add_argument('--test',action='store_true');p.add_argument('ids',type=int,nargs='*')
    a=p.parse_args()
    paired=ROOT/'leafall.bin';sha=digest(paired)
    assert json.loads((ROOT/'proofs'/'leafall.json').read_text())['spaces_sha256']==sha
    with tempfile.TemporaryDirectory(prefix='mlverify_',dir=ROOT)as tmp:
        t=Path(tmp);d=t if a.replay else ROOT
        if a.test or a.replay:
            exe=t/('mlcut.exe'if os.name=='nt'else'mlcut')
            def build(extra):
                subprocess.run(['rustc','--edition=2021','-Awarnings','-O','-C','target-cpu=native',*extra,str(ROOT/'mlcut.rs'),'-o',str(exe)],cwd=t,check=True)
            build(['--test'])
            out=subprocess.check_output([str(exe),'--test-threads=1'],cwd=ROOT,text=True)
            assert '3 passed; 0 failed'in out
            print(out.strip(),flush=True)
            if a.replay:build([])
            if a.test and not a.replay and not a.ids:return
        for i in a.ids or [411,413]:
            n=JOBS[i][0]
            if a.replay:
                out=subprocess.check_output([str(exe),str(paired),str(i),'0',str(n),'24','64','19',f'ml{i}','0','0','2'],cwd=d,text=True)
                assert 'HIT'not in out and out.startswith(f'{i} 0 {n} ')
            rec=check(d,i,sha);path=ROOT/'proofs'/f'miss{i}.json'
            if a.collect:path.write_text(json.dumps(rec,indent=1)+'\n',encoding='ascii')
            assert rec==json.loads(path.read_text())
            print(i,'replay verified'if a.replay else'archive verified',flush=True)
if __name__=='__main__':main()
