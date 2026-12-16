"""Recompute the saturation test at three-spaces through a W center.

These runs require the lower-bound inputs in the main binary
note, the four-occurrence theorem, and rank 17 lower bounds for the listed planes.
A default invocation checks the archived proof against the raw files.
"""
import argparse,subprocess,tempfile,json,hashlib,re,os
from pathlib import Path
ROOT=Path(__file__).resolve().parent
JOBS={
414:([23295442,168544,1939,'6bc2df64352a9f19',51020,17,9],
     [213291,22428,88015,22428,826,0],'c3587e54856dfe84',
     [22428,2544300,88208212,142006,19376,1160,0,1902,45648,2015445408422992402]),
416:([2945178,41023,5660,'844d14d8256e5225',258072,74,36],
     [876807,87182,391825,87182,3939,0],'2bea66b9b3347784',
     [87182,11696012,429942913,693459,75270,1628,0,48524,1164576,4724649252593356510]),
427:([135132938,304119,13291,'96a113de14ffbad1',52872,25,2],
     [115131,18081,28726,18081,275,0],'ca30d28c9a5ea3d8',
     [18081,1012494,56998748,86806,9027,405,0,34026,816624,5494587801360030365]),
432:([68564964,138140,11674,'77242ba53fecc849',49924,138,0],
     [858960,190308,4014,190308,2540,0],'60f786907a12dee9',
     [190308,14586545,677939913,906540,187526,454,29163,138294,5418792,1430324040591608818])
}
def words(p):return p.read_text(encoding='utf-8-sig').splitlines()
def hashtext(s):return hashlib.sha256(''.join(r+'\n'for r in s).encode('ascii')).hexdigest()
def audit(d,i):
    setup,tally,code,lift=JOBS[i]
    inp=words(d/f'flat{i}.profiles')
    logs=words(d/f'full{i}.transcript')
    raw=(d/f'full{i}.bin').read_bytes()
    assert len(inp)==len(logs)==setup[5]+setup[6]
    assert len(raw)==102*tally[3]
    vals=[0]*6;last=0;hit=0
    for row,q in zip(inp,logs):
        key,sat,n,*points=map(int,row.split())
        assert last<key<=setup[2]and sat in (0,1)and len(points)==17
        assert all(0<x<512 for x in points)
        assert 1<=n<=3001 and (sat or n==3001)
        last=key;hit+=sat
        s=q.split();assert int(s[0])==key and len(s)==8
        a=list(map(int,s[1:-1]));vals=[v+t for v,t in zip(vals,a)]
        assert a[5]==0 and a[0]<=3000000 and a[1]>=a[3]>=a[4]
        if sat:assert a[3]>0
    assert vals==tally and hit==setup[5] and logs[-1].split()[-1]==code
    assert lift[0]==tally[3]and lift[8]==72*lift[6]+24*lift[7]
    return dict(id=i,profile_run=setup,completion=tally,hash=code,lifts=lift,profiles_sha256=hashtext(inp),
                transcript_sha256=hashtext(logs),projected_sha256=hashlib.sha256(raw).hexdigest())
def outside(i):
    n=JOBS[i][3]
    ext=[n[0],n[6],n[7],17*(9*n[6]+3*n[7])]
    assert ext[-1]=={414:97002,416:2474724,427:1735326,432:11514933}[i]
    return ext
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser()
    arg=p.add_mutually_exclusive_group()
    arg.add_argument('--collect',action='store_true')
    arg.add_argument('--replay',action='store_true')
    p.add_argument('ids',type=int,nargs='*')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='sixflat_')as folder:
        compiled={}
        d=Path(folder)if a.replay else ROOT
        def run(k,*args):
            if k not in compiled:
                exe=d/(k+('.exe' if os.name=='nt'else''))
                subprocess.run(['rustc','--edition','2021','-Awarnings','-O','-C','target-cpu=native',
                               str(ROOT/(k+'.rs')),'-o',str(exe)],cwd=d,check=True)
                compiled[k]=exe
            print('Running',k,*args,flush=True)
            r=subprocess.check_output([str(compiled[k]),*map(str,args)],cwd=d,text=True)
            assert 'HIT'not in r
            line=r.strip().splitlines()[-1]
            print(line,flush=True);return line
        for i in a.ids or JOBS:
            setup,tally,code,lift=JOBS[i]
            if a.replay:
                res=run('flat17',100000,3000,i)
                expect='{} nodes {} raw {} canonical {} digest {} stop false search {} solved {} left {} '.format(i,*setup)
                assert res.startswith(expect)
                res=run('flatorder',i,10000,2000000 if i==416 else 3000000,'full'+str(i))
                assert res==f'{i} {tally} {code}'
                res=run('planelift',1000000,8,i)
                assert res.startswith(f'{i} Report ') and list(map(int,re.findall('[0-9]+',res.split('}')[0])))==[i,*lift]
                v=run('extplane',1000000,8,i)
                assert v.startswith(f'{i} Outside ') and list(map(int,re.findall('[0-9]+',v.split('}')[0])))==[i,*outside(i)]
            else:
                if i>=427:
                    u,=words(ROOT/f'inner{i}.log')
                    assert u.startswith(f'{i} Report ') and list(map(int,re.findall('[0-9]+',u.split('}')[0])))==[i,*lift]
                lines=words(ROOT/('extplane.log' if i<427 else f'outer{i}.log'))
                v,=[l for l in lines if l.startswith(f'{i} Outside ')]
                assert not any('HIT'in l for l in lines)
                assert list(map(int,re.findall('[0-9]+',v.split('}')[0])))==[i,*outside(i)]
            x=audit(d,i)
            x['exterior']=outside(i)
            path=ROOT/'proofs'/f'flat{i}.json'
            if a.collect:path.write_text(json.dumps(x,indent=1)+'\n',encoding='ascii')
            assert json.loads(path.read_text())==x
            print(i,'replay passed'if a.replay else 'archived files verified',flush=True)
if __name__=='__main__':main()
