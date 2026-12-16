"""Replay the rank-16 row-span extension test with optional cross-check."""
import hashlib,subprocess,sys,tempfile,os,argparse,ast,json
from pathlib import Path
D=Path(__file__).resolve().parent
def lines(f):return f.read_text(encoding='utf-8-sig').splitlines()
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('--collect',action='store_true')
    p.add_argument('--cross',action='store_true')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='restore_',dir=D)as t:
        tmp=Path(t)
        path=D/'proofs'/'rowrestore.json'
        def run(*cmd):
            return subprocess.check_output([str(c)for c in cmd],cwd=tmp,text=True).strip()
        seeds=tmp/'seeds.txt'
        seed=run(sys.executable,'-B',D/'rowsets.py',seeds)
        assert len(lines(seeds))==241
        print(seed,flush=True)
        exe=tmp/('rowrestore.exe'if os.name=='nt'else'rowrestore')
        run('rustc','-Awarnings','--edition=2021','-O',D/'rowrestore.rs','-o',exe)
        out=run(exe,seeds,1,tmp/'results')
        print(out,flush=True)
        assert out.endswith('done full=true')and 'HIT'not in out and len(lines(tmp/'results'))==241
        result=dict(seeds=digest(seeds),classification=seed.splitlines(),output=out.splitlines(),
                    work=hashlib.sha256('\n'.join(lines(tmp/'results')).encode('ascii')).hexdigest())
        if a.cross:
            cross=run(sys.executable,'-B',D/'rowaudit.py','both',seeds)
            rows=cross.splitlines()
            counts=ast.literal_eval(rows[0])
            assert counts['sets']==92 and sum(counts['first obstruction at '+str(i)]for i in range(3))==565248
            controls=[s for s in rows if s[:2]in ('0 ','1 ')]
            assert len(controls)==2
            result['cross']=dict(projections=counts,controls=controls)
            print(result['cross'])
        if a.collect:
            assert a.cross
            path.write_text(json.dumps(result,indent=1)+'\n',encoding='ascii')
        archive=json.loads(path.read_text())
        if not a.cross:del archive['cross']
        assert result==archive
        print('Row extension proof verified.')
if __name__=='__main__':main()

