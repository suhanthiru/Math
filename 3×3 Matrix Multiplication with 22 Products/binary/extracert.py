"""Replay all extra simple points on the split row spans."""
from extrarows import extra
from splitline import lists
from splitfinal import write
from widecert import *
def main():
    if not __debug__:raise ValueError('enable assertions')
    r={}
    f=ROOT/'splitwide.json'
    r['paired']=digest(f)
    assert f.read_bytes()==(ROOT/'splitsets.json').read_bytes()
    cases=lists(json.loads(f.read_text(encoding='ascii')))
    data=extra(cases)
    assert len(data)==2053 and all(17<=t[1]<=21 for t in data)
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='extras_')as d:
        d=Path(d);exe=d/('rowgeneral.exe'if os.name=='nt'else'rowgeneral')
        subprocess.run(['rustc','-Awarnings','-O','--edition=2021',str(ROOT/'rowgeneral.rs'),'-o',str(exe)],cwd=d,check=True)
        for n in range(17,22):
            v=[t for t in data if t[1]==n];inp=d/f'input{n}.txt';write(inp,v)
            assert inp.read_bytes()==(ROOT/f'extrasub{n}.txt').read_bytes()
            log=d/f'log{n}.txt';bin=d/f'out{n}.bin'
            end=subprocess.check_output([str(exe),str(inp),'1',str(log),str(bin)],cwd=d,text=True)
            assert end.startswith('done full=true')and'HIT'not in end
            assert log.read_bytes()==(ROOT/f'extra{n}.work').read_bytes()
            assert bin.read_bytes()==(ROOT/f'extra{n}.list').read_bytes()
            counts=check_work(log,v);direct=vectors(bin)
            assert sum(k for i,j,k in direct)==counts['flips']
            print(n,counts,direct,flush=True)
            r[str(n)]=dict(counts=counts,direct=direct,full=digest(bin),sets=digest(inp),work=digest(log))
    f=ROOT/'proofs'/'extra.json'
    if '--collect'in sys.argv:f.write_text(json.dumps(r,indent=1)+'\n',encoding='ascii')
    assert json.loads(f.read_text())==r
    print('Extra split spaces matched.')
if __name__=='__main__':main()

