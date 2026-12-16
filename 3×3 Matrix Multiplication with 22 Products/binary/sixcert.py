"""Independent class-248 checks and six-factor completion over F2.

--replay recomputes the proof from Rust source in a local temporary folder.
The default mode only compares archives and verifies one projected example.
"""
import argparse,ast,json,hashlib,os,re,subprocess,sys,tempfile
from pathlib import Path
from tangent import restorations
D=Path(__file__).resolve().parent
OUT=D/'proofs'/'c248.json'
SHA='978a748202bee6cbf6aa7a4a85f90de2de9f86b794b63be1623985b7d78914f5'
SEARCH='slot 248 tree 40757669 raw 2246353 profiles 50032 hash 2915c106edd5973d totals [41575227, 15825358, 1292, 1298515]'
AUDIT='Audit { lists: 1298515, extras: 1734753, admissible: 129121, classes: [63665, 0, 0, 0], rows: [355097936, 0, 0, 0] }'
def digest(path):
    h=hashlib.sha256()
    with path.open('rb')as f:
        for t in iter(lambda:f.read(1<<20),b''):h.update(t)
    return h.hexdigest()
def check(d):
    first=d/'projected248.txt'
    if first.exists():assert digest(first)==SHA
    assert (d/'sixaudit.log').read_text().strip()==AUDIT
    log=(d/'allsix.log').read_text().splitlines()
    assert len(log)==2 and log[0].startswith('example 8 ')
    example=ast.literal_eval(log[0].split(' ',2)[-1])
    assert len(example)==21 and sum(0<x<8 for x,y,z in example)==6
    assert not list(restorations(example,8))
    counts=list(map(int,re.findall(r'\d+',log[1].split('hist:')[0])))
    assert counts==[4804512,12014892,0,0,8379969400384918608,1298515,1734753,1734753,129121,128958,355097936]
    rows=(d/'allsix.work').read_text().splitlines()
    assert len(rows)==64
    prev=[0]*9
    for j,l in enumerate(rows,1):
        t=l.split();assert len(t)==10
        v=list(map(int,t[:9]))
        assert v[0]==20000*j and v[7:]==[0,0]
        assert all(b>=a for a,b in zip(prev,v));prev=v
    return {'projected':SHA,'search':SEARCH,'audit':AUDIT,'control':example,
            'enumeration':log[1].rsplit(' ',1)[0],
            'progress_sha256':hashlib.sha256(('\n'.join(rows)+'\n').encode()).hexdigest()}
def main():
    if not __debug__:raise RuntimeError('enable Python assertions')
    p=argparse.ArgumentParser()
    p.add_argument('--replay',action='store_true')
    p.add_argument('--collect',action='store_true')
    a=p.parse_args()
    record=check(D)
    if a.collect:OUT.write_text(json.dumps(record,indent=1)+'\n',encoding='ascii')
    assert record==json.loads(OUT.read_text())
    print('Recorded summaries and positive control checked.',flush=True)
    if not a.replay:return
    with tempfile.TemporaryDirectory(dir=D,prefix='class248_') as d:
        d=Path(d)
        for src,cmd,out in [('suball',['248','projected248.txt'],'projected.log'),
                            ('sixaudit',['0','1298515'],'sixaudit.log'),
                            ('sixfinish',['0','1298515','allsix.work'],'allsix.log')]:
            x=d/(src+('.exe'if os.name=='nt'else''))
            print('Recompiling and running',src,flush=True)
            subprocess.run(['rustc','-Awarnings','--edition=2021','-O','-C','target-cpu=native',str(D/(src+'.rs')),'-o',str(x)],check=True,cwd=d)
            with (d/out).open('wb')as f:
                subprocess.run([str(x),*cmd],check=True,cwd=d,stdout=f)
            if src=='suball':
                assert (d/out).read_text().strip()==SEARCH
                assert digest(d/'projected248.txt')==SHA
            if src=='sixaudit':assert (d/out).read_text().strip()==AUDIT
        assert check(d)==record
    print('Complete slot-248 and six-row replay passed.')
if __name__=='__main__':main()
