"""Recompile and replay the type-478 rank-two exclusion over F2."""
from splitfinal import generate,finalsets,write
import splitaudit,tempfile,subprocess,hashlib,os,sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def digest(s):return hashlib.sha256(s).hexdigest()
def check():
    if not __debug__:raise ValueError('enable assertions')
    rec={}
    cases=generate(rec)
    assert rec['census']==dict(subspaces=48112,bases=18432,hits=682,decompositions=5368,spans=2776)
    saved=json.dumps(cases).encode('ascii')
    assert saved==(ROOT/'splitsets.json').read_bytes()
    rec['paired_spaces']=digest(saved)
    q,rec['line']=finalsets(cases)
    assert len(q)==8 and all(a[1:3]==(18,4)for a in q)
    print(rec['line'],flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='splitcert_')as d:
        d=Path(d);a=d/'systems.txt';write(a,q)
        assert a.read_bytes()==(ROOT/'splitfinal.txt').read_bytes()
        rec['systems']=digest(a.read_bytes())
        exe=d/('rowrestore.exe'if os.name=='nt'else'rowrestore')
        subprocess.run(['rustc','-O','--edition=2021','-Awarnings',str(ROOT/'rowrestore.rs'),'-o',str(exe)],cwd=d,check=True)
        logs=subprocess.check_output([str(exe),str(a),'1','systems.work'],cwd=d,text=True).strip().splitlines()
        assert len(logs)==5 and logs[-1]=='done full=true'
        assert 'sets: 8, dirs: 0, projs: 0' in logs[1]
        assert all('sets: 0' in logs[j] for j in (0,2,3))
        rec['column_test']=logs[1]
    rec['cross']=splitaudit.main(cases)
    for k in (2,3):
        assert rec['line'][f'{k}_tested']==rec['cross'][f'tested{k}']
        assert rec['line'].get(f'{k}_survive',0)==rec['cross'].get(f'passed{k}',0)
    assert rec['cross']['blocked_planes']==56 and rec['cross']['passed2']==8
    f=ROOT/'proofs'/'split16.json'
    if '--collect'in sys.argv:f.write_text(json.dumps(rec,indent=1)+'\n',encoding='ascii')
    assert json.loads(f.read_text())==rec
    print('Split line matched, no lift.')
if __name__=='__main__':check()

