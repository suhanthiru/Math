"""Replay rank-17 paired-space generation and full W tests for 411 and 413.

With no arguments audit the archived data. To reproduce the input from the
rank-14 quotient run sixcert.py --replay. A standalone full run is available
with --replay --from-table. All temporary outputs stay in this directory.
"""
from pathlib import Path
import os,subprocess,json,argparse,tempfile,hashlib,struct
from collections import Counter
from sixcert import SHA,digest,SEARCH
from geo import basis
ROOT=Path(__file__).resolve().parent
JOBS={411:(48761,24,196199880),413:(55256,23,101851041)}
COL='spaces bases batches dimension calls raw two roots mixed balanced slots tests exterior possible strict maxdim'.split()
END='1298515 41184 10397 686853 2344128 2988603 48761 55256 985dbe3a1f977d51'
SAMPLE='samples [[15, 387, 3348, 112, 246, 0], [23, 573, 3684, 151, 36, 0]]'
def lines(p):return p.read_text(encoding='utf-8-sig').splitlines()
def text_hash(x):return hashlib.sha256(''.join(l+'\n'for l in x).encode('ascii')).hexdigest()
def unit(t,b,c):
    # Bits 1..5 are literal matrix entries divided by 8. Low bit is
    # the dot product of the top row with t.
    if b%3!=c//3:return 0
    a=1<<(3*(c%3)+b//3)
    return (a>>3&62)|(a&t).bit_count()
def independent(bfile):
    # Expand against every matrix-unit pair in the last two slots.
    targets=[[]]+[[unit(t,b,c)for b in range(9)for c in range(9)]for t in range(1,8)]
    ix=[tuple(i for i in range(9)if x>>i&1)for x in range(512)]
    sizes=Counter()
    for v in struct.iter_unpack('<52H',bfile.read_bytes()):
        t=v[0]
        assert 1<=t<=7
        sizes[str(t)]+=1
        r=[0]*81;ps=[]
        for a,b,c in zip(v[1::3],v[2::3],v[3::3]):
            assert 0<a<64 and 0<b<512 and 0<c<512
            ps.append(sum(a<<(6*j)for j in ix[b]))
            for j in ix[b]:
                for k in ix[c]:r[9*j+k]^=a
        assert r==targets[t]and len(basis(ps))==17
    assert sizes=={str(k):v for k,v in enumerate([11507,15335,15607,12816,13122,20610,15020],1)}
    return dict(sizes)
def prepare(d):
    p=d/'leafall.bin';w=lines(d/'leafall.work')
    assert p.stat().st_size==104*104017 and w[-1]==END
    assert len(w)==40
    last=[0]*8
    for j,line in enumerate(w,1):
        row=line.split()
        assert len(row)==9 and len(row[-1])==16
        data=list(map(int,row[:-1]))
        assert data[0]==min(j*32768,1298515)
        assert all(a<=b for a,b in zip(last,data))
        last=data
    assert lines(d/'leafaudit.log')==[SAMPLE]
    x=dict(input=SHA,spaces_sha256=digest(p),records_sha256=text_hash(w),
           final=END,sample=SAMPLE,matrix_unit_checks=independent(p))
    print('Verified 104,017 paired spaces by direct unit evaluation.',flush=True)
    return x
def audit(d,i):
    size,dim,count=JOBS[i]
    p=d/f'lift{i}.work';hit=d/f'lift{i}.hit'
    assert hit.stat().st_size==0
    w=lines(p)
    assert len(w)==(size+63)//64
    totals=Counter();md=0
    for j,line in enumerate(w):
        a=line.split()
        assert len(a)==21
        h,l,r=map(int,a[:3])
        assert (h,l,r)==(i,64*j,min(size,64*j+64))
        assert all(len(s)==16 and int(s,16)>=0 for s in a[-2:])
        v=dict(zip(COL,map(int,a[3:-2])))
        assert min(v.values())>=0 and v['spaces']==r-l
        assert v['spaces']<=v['batches']<=v['bases']<=64*v['batches']
        assert 17*v['batches']<=v['dimension']<=v['maxdim']*v['batches']
        assert 17<=v['maxdim']<=dim
        assert v['calls']==(6 if i==411 else 4)*v['batches']+18*v['roots']
        assert v['raw']>=v['two']>=v['roots']+v['mixed']
        assert v['slots']>=v['mixed']+v['balanced']
        assert v['tests']==v['exterior']+8*v['mixed']+12*v['balanced']
        assert v['strict']>=v['possible']
        md=max(md,v.pop('maxdim'));totals.update(v)
    assert totals['spaces']==size and totals['bases']==count
    print(i,dict(totals),flush=True)
    return dict(id=i,input=digest(d/'leafall.bin'),width=64,limit=dim,probe_cutoff=20,
                blocks=len(w),sha256=text_hash(w),maxdim=md,counts=dict(totals))
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser()
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--replay',action='store_true')
    mode.add_argument('--collect',action='store_true')
    p.add_argument('--from-table',action='store_true')
    p.add_argument('--prepare-only',action='store_true')
    p.add_argument('ids',nargs='*',type=int)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='leafproof_',dir=ROOT)as tmp:
        d=Path(tmp)if a.replay else ROOT
        compiled={}
        def run(k,*args,log=None):
            if k not in compiled:
                exe=d/(k+('.exe'if os.name=='nt'else''))
                subprocess.run(['rustc','--edition','2021','-O','-C','target-cpu=native','-Awarnings',str(ROOT/(k+'.rs')),'-o',str(exe)],cwd=d,check=True)
                compiled[k]=exe
            print('Running',k,*args,flush=True)
            out=subprocess.check_output([str(compiled[k]),*map(str,args)],cwd=d,text=True)
            if log:(d/log).write_text(out,encoding='ascii')
            assert 'HIT'not in out
            print(out.strip()[:220],flush=True)
            return out.strip()
        def record(name,x):
            f=ROOT/'proofs'/(name+'.json')
            if a.collect:f.write_text(json.dumps(x,indent=1)+'\n',encoding='ascii')
            assert json.loads(f.read_text())==x
        source=ROOT/'projected248.txt'
        if a.from_table:
            assert a.replay
            source=d/'projected248.txt'
            assert run('suball',248,source)==SEARCH
        assert digest(source)==SHA
        if a.replay:
            run('leafmap',source,'leafall',2000000)
            run('leafaudit','leafall.bin',log='leafaudit.log')
        record('leafall',prepare(d))
        if a.prepare_only:return
        for i in a.ids or JOBS:
            size,dim,_=JOBS[i]
            if a.replay:run('leafrun','leafall.bin',i,0,size,dim,64,20,'lift'+str(i))
            record('flat'+str(i),audit(d,i))
            print('Replayed'if a.replay else 'Archived results verified',i,flush=True)
if __name__=='__main__':main()
