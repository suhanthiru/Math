"""Verify recorded paired-span coverage. Use --replay for full enumeration.

Run in binary with Python assertions. Compile each program in its own
temporary subdirectory inside the project. Does not use a downloaded
list of accepted outputs from the matrix multiplication paper.
"""
import hashlib,argparse,json,ast,os,tempfile,subprocess
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parent
DATA=ROOT/'schemes.bin'
HASH='6bfdf6d82590d4aac323191ba737c881dd3335f6f6a854341024ed213efea2ed'
SHARED='oriented forms spaces hull17_21 hull18_21 hull17_20 '
JOBS={
 'pairspan':('oriented simple max_size hyperplanes viable tangent_tests'.split(),24),
 'span19':('oriented forms spaces flats live masks ranktwo classes tangent_possible drop_tests'.split(),4),
 'span18':('oriented forms spaces flats live masks ranktwo codim4 codim5 repeated shifted external translates'.split(),0),
 'star17':((SHARED+'masks ranktwo pairs triples distinct4 distinct3 tangent translated direct').split(),0),
 'plane17':((SHARED+'calls trials solutions nonempty balanced mixed tests checks').split(),0),
}
def check(d,key):
    cols,width=JOBS[key]
    rows=(d/(key+'.work')).read_text(encoding='utf-8-sig').splitlines()
    starts=list(range(0,64159,256))
    assert len(starts)==len(rows)
    hist=[0]*width;stats=Counter();counts=[]
    special=key in ('star17','plane17')
    if special:
        peer='span18' if key=='star17' else 'star17'
        baseline=(ROOT/(peer+'.work')).read_text(encoding='utf-8-sig').splitlines()
        assert len(baseline)==len(rows)
    nhash=1 if special else 2
    for first,row in zip(starts,rows):
        n=len(cols)+2+nhash;parts=row.split(maxsplit=n)
        assert len(parts)==n+int(bool(width))
        start,stop=map(int,parts[:2]);assert start==first and stop==min(first+256,64159)
        for x in parts[n-nhash:n]:assert len(x)==16 and int(x,16)>=0
        r=dict(zip(cols,map(int,parts[2:n-nhash])))
        assert r['oriented']==3*(stop-start) and min(r.values())>=0
        if width:
            h=ast.literal_eval(parts[-1]);assert len(h)==width and min(h)>=0
            hist=[x+y for x,y in zip(hist,h)]
        if key=='pairspan':
            assert 23*r['oriented']<=r['simple']<=r['max_size']*r['oriented']
            assert r['hyperplanes']==16383*r['oriented']
            assert sum(h)==r['viable'] and h[0]==h[1]==0
            assert r['tangent_tests']>=21*r['viable']
            stats['max_size']=max(stats['max_size'],r.pop('max_size'))
        elif special:
            b=baseline[first//256].split()
            assert r['hull17_21']+r['hull18_21']<=r['spaces']
            if key=='star17':
                assert parts[:3]==b[:3] and parts[6]==b[10]
                assert parts[8:10]==b[7:9] and parts[-1]==b[-1]
                assert r['triples']<=r['pairs'] and r['translated']<=r['tangent']
                assert r['masks']>=r['ranktwo'] and r['direct']<=r['spaces']
            else:
                assert parts[:8]==b[:8]
                assert r['tests']==72*r['balanced']+24*r['mixed']
                assert r['checks']==0 and r['nonempty']<=r['hull17_20']
                assert r['trials']>=r['solutions']>=r['nonempty']
        else:
            assert r['spaces']>=r['flats']>=r['live']
            assert r['masks']>=r['ranktwo'] and r['live']<=r['oriented']
            if key=='span19':
                assert sum(h)==r['flats'] and r['tangent_possible']<=r['classes']
            else:
                assert r['codim4']+r['codim5']==r['flats'] and r['translates']<=r['shifted']
                counts.append(r['codim4'])
        stats.update(r)
    assert stats['oriented']==3*64159
    digest=hashlib.sha256(''.join(t+'\n'for t in rows).encode('ascii')).hexdigest()
    if key=='pairspan':assert stats['hyperplanes']==3153350691
    if key=='span18':
        exp=[int(row.split()[5])for row in (ROOT/'span19.work').read_text(encoding='utf-8-sig').splitlines()]
        assert counts==exp
    print(key,dict(stats),hist,flush=True)
    return dict(key=key,input=HASH,blocks=len(rows),sha256=digest,totals=dict(stats),hist=hist)
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser()
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--collect',action='store_true')
    mode.add_argument('--replay',action='store_true')
    p.add_argument('keys',nargs='*')
    a=p.parse_args()
    assert hashlib.sha256(DATA.read_bytes()).hexdigest()==HASH
    for key in a.keys or JOBS:
        assert key in JOBS
        f=ROOT/'proofs'/(key+'.json')
        with tempfile.TemporaryDirectory(dir=ROOT,prefix='spanproof_')as tmp:
            d=Path(tmp)
            if a.replay:
                exe=d/(key+('.exe'if os.name=='nt'else''))
                subprocess.run(['rustc','--edition','2021','-Awarnings','-O','-C','target-cpu=native',
                                str(ROOT/(key+'.rs')),'-o',str(exe)],check=True,cwd=d)
                with (d/'out.txt').open('wb')as out:
                    subprocess.run([str(exe),str(DATA),'0','64159',key+'.work',*(['0'] if key=='plane17' else [])],cwd=d,stdout=out,check=True)
                log=(d/'out.txt').read_text()
                assert 'HIT'not in log and len(log.splitlines())==251
            got=check(d if a.replay else ROOT,key)
            if a.collect:f.write_text(json.dumps(got,indent=1)+'\n',encoding='ascii')
            assert json.loads(f.read_text())==got
            print('Replayed'if a.replay else 'Audited',key,flush=True)
if __name__=='__main__':main()
