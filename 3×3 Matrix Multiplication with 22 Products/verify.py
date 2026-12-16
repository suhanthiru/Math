"""Replay the exact checks. Pass --full for the catalogue census and support tree."""
import argparse, hashlib, os, subprocess, sys, tempfile
from pathlib import Path
import collision, catalogue, screen

ROOT=Path(__file__).resolve().parent
PY=sys.executable
def digest(p):
    return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def run(*args,cwd=ROOT,**kwargs):
    print('Checking',*args,flush=True)
    return subprocess.run(args,cwd=cwd,check=True,**kwargs)

def local_tests():
    # Positive control: the W block plus three independent singleton blocks
    # must survive all three saturated-mode necessary tests.
    w=((2,1,1,4,8,16),(1,2,1,4,8,16),(1,1,2,4,8,16))
    assert screen.necessary(w)=='unresolved'
    assert list(catalogue.collisions(list(zip(*w))))
    for i in range(3):
        for j in range(3):
            for k in range(3):
                numerator=sum(c*t**(i+j+k) for c,t in [(1,4),(-2,2),(1,0)])
                assert numerator%8==0 and (numerator//8)%2==int(i+j+k==2)
    collision.controls()
    # Shared W terms each have a different ordered AB pair of vector indices.
    blocks=collision.base(20)
    assert len({(a,b) for a,b,c in blocks})==len(blocks)==23
    with tempfile.TemporaryDirectory(dir=ROOT) as z:
        fn=Path(z)/'trial.cnf'
        collision.cnf(fn)
        assert digest(fn)==digest(ROOT/'collision.cnf')=='63fb5a419d216a0a37bc2537f91874191aba6cd7f8a85748f11a9ba2975ee46d'

def full():
    # Rebuild the large intermediate files in an isolated project subfolder.
    with tempfile.TemporaryDirectory(dir=ROOT) as z:
        tmp=Path(z)
        run(PY,ROOT/'catalogue.py',cwd=tmp)
        binfile=tmp/'schemes.bin'
        assert hashlib.sha256(binfile.read_bytes()).hexdigest()=='6bfdf6d82590d4aac323191ba737c881dd3335f6f6a854341024ed213efea2ed'
        exe=tmp/('overlap.exe' if os.name=='nt' else 'overlap')
        run('rustc','-O',ROOT/'overlap.rs','-o',exe,cwd=tmp)
        with (tmp/'six.txt').open('wb') as out:
            run(exe,'6',cwd=tmp,stdout=out)
        assert digest(tmp/'six.txt')==digest(ROOT/'classes6.txt')
        result=run(PY,'support.py','4',stdout=subprocess.PIPE)
        assert result.stdout.decode().splitlines()==(ROOT/'support.log').read_text().splitlines()
        print(result.stdout.decode().splitlines()[-1])

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Do not disable Python assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    run(PY,'-m','unittest','-v','test_checker')
    run(PY,'independent.py')
    run(PY,'finite/replay.py')
    run(PY,'search/projection.py')
    run(PY,'search/universal.py')
    local_tests()
    assert digest(ROOT/'classes6.txt')=='d9014c76452f53d0103fb423bf7d6cb750469bcbdeab25cba28829d216994697'
    assert digest(ROOT/'support.log')=='edf4c336d3941e5a3584d7ad516660ab150ac4889f62c4102524ddb3713c25a5'
    assert not screen.verify(6)
    if args.full: full()
    print('Passed', 'including regenerated six-subsets and support tree' if args.full else 'using the stored six-subset census and support log')

