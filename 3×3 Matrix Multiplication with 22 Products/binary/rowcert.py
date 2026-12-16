"""Replay the binary row constraints. The classification of slots 410 and 249
uses the unconditional table and two separate enumeration procedures.
No recorded lower bound on rank 22 with special first factors is used.
"""
import subprocess as sp
import tempfile,hashlib,sys,os
from pathlib import Path
D=Path(__file__).resolve().parent
H5='ee806b476d8b58f79d965f8868e8d12275a00b340081bd2812c15feb2a1440eb'
H6=['6935682140c88f8e7ae4c10f08beea5acaaebb172ad7d023032f64c7cd2a3a14',
    'db6e0ef6120f2323337bc1f3e35d9737fc0853cd19aa175ee12a2854bc2671f9']
def main():
    if not __debug__:raise RuntimeError('enable assertions')
    with tempfile.TemporaryDirectory(dir=D,prefix='rowproof_')as t:
        t=Path(t)
        def run(*params):
            cmd=list(map(str,params))
            p=sp.run(cmd,cwd=t,text=True,capture_output=True)
            if p.returncode:
                print(p.stdout,p.stderr);p.check_returncode()
            return p.stdout.strip()
        def rust(s):
            f=t/(s+('.exe'if os.name=='nt'else''))
            run('rustc','--edition=2021','-Awarnings','-O',D/(s+'.rs'),'-o',f)
            return f
        def py(s,*a):return run(sys.executable,'-B',D/(s+'.py'),*a)
        def cmp(f):
            assert (t/f).read_text().splitlines()==(D/f).read_text().splitlines()
        if '--point-only'not in sys.argv:
            log=py('rect')
            assert 'matches {2: 6, 1: 2}'in log
            print('All 454 rectangular profiles checked independently.',flush=True)
        log=run(rust('suball'),249,'projected249.txt')
        print(log,flush=True)
        assert log=='slot 249 tree 20461 raw 1587 profiles 83 hash 90c35a527da4bde2 totals [2746, 504, 3, 117]'
        cmp('projected249.txt')
        q=py('rowpoint',249)
        assert q=="249 Counter({(1, 1): 1638, (2, 2): 333, 'lists': 117})"
        print(q,flush=True)
        r=py('rowfive')
        assert r.splitlines()[-1]=='sorted 529 '+H5
        assert hashlib.sha256((t/'projected5.bin').read_bytes()).hexdigest()==H5
        assert (D/'projected5.bin').read_bytes()==(t/'projected5.bin').read_bytes()
        if '--ungrouped'in sys.argv:
            assert py('rowfive','--ungrouped').splitlines()[-1]=='sorted 529 '+H5
        u=py('tanscan','projected5.bin')
        assert u.endswith('tested Counter({84: 478, 80: 51}) W hits 0')
        v=run(rust('tan'),'projected5.bin')
        assert v=='points {80: 51, 84: 478} hits 0'
        print(v,flush=True)
        if '--point-only'not in sys.argv:
            z=py('rowspace')
            c=[l for l in z.splitlines()if l.startswith('count ')]
            assert c==[f'count {n} hash {h}'for n,h in zip([63372,22554],H6)]
            print(*c,sep='\n')
        print('Row replay passed.')
if __name__=='__main__':main()
