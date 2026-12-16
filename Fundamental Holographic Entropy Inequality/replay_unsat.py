#!/usr/bin/env python3
"""Rebuild the optional SAT inputs and/or check archived DRAT refutations.

Run from the package directory. The proof of the T8 obstruction in the
manuscript, the default verification and the Lean proof require no solver.
"""
from pathlib import Path
import argparse, gzip, os, shutil, subprocess, sys, tempfile

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT/'code'))
from verify import require
from encode import solve, masks
from batch import E22, E23, U6
import json
import t8_cnf

def raw(name):
    path=ROOT/'certificates'/name
    if path.exists():
        return path.read_bytes()
    return gzip.decompress(Path(str(path)+'.gz').read_bytes())

def generate(tag,out):
    if tag=='T8':
        clauses,n,d=t8_cnf.problem()
        out.write_bytes(f'p cnf {n} {len(clauses)}\n'.encode()+t8_cnf.dimacs(clauses))
    elif tag=='U6':
        # Original public generator, realizable domain, no symmetry flag.
        subprocess.run([sys.executable,'third_party/hip/make_cnf.py','U6',
                        '1','realizable',str(out)],check=True,timeout=1200)
    else:
        options=dict(cnf_path=out,backend='g4',timeout=120)
        mode='real'
        if tag=='F7_interval':
            f=json.loads(Path('records/hip.json').read_text())['F7']
            v=[c if m&1 else 0 for m,c in zip(masks(7),f,strict=True)]
            mode='grid'
            options.update(force=False,backend='cadical195',timeout=250)
        elif tag=='e22red':
            v=E22
            options.update(reduced=True)
        elif tag=='e23':
            v=E23
        elif tag=='u6local':
            v=U6
            options.update(subset=[tuple([0]*17+[1]*6)])
        else:
            raise KeyError(tag)
        info,_=solve(v,1,mode,**options)
        print(tag,'solver',info,flush=True)
        require(out.is_file(),'generation incomplete')
    # A comparison of the line content allows either Windows or Unix line endings.
    require(out.read_bytes().replace(b'\r\n',b'\n')==raw(tag+'.cnf').replace(b'\r\n',b'\n'),
            'different generated input for '+tag)
    print(tag,'regenerated formula matches',flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--drat-trim',metavar='EXE',help='use an external drat-trim binary')
    ap.add_argument('--regenerate',action='store_true',help='regenerate and compare CNFs with PySAT and NumPy')
    ap.add_argument('names',nargs='*',help='T8 e22red e23 u6local U6 F7_interval')
    args=ap.parse_args()
    require(__debug__,'do not use -O')
    checker=None
    if args.drat_trim:
        location=shutil.which(args.drat_trim)
        if not location:ap.error('drat-trim executable not found')
        checker=str(Path(location).resolve())
    if not args.regenerate and not checker:ap.error('supply --regenerate, --drat-trim or both')
    cases=['T8','e22red','e23','u6local','U6','F7_interval']
    (ROOT/'tmp').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/'tmp') as folder:
        for tag in args.names or cases:
            require(tag in cases,'unknown case')
            path=Path(folder)/(tag+'.cnf')
            if args.regenerate:generate(tag,path)
            if checker:
                # Check the certificate bytes against the packaged formula directly.
                path.write_bytes(raw(tag+'.cnf'))
                proof=path.with_suffix('.drat')
                proof.write_bytes(raw(proof.name))
                r=subprocess.run([checker,path.name,proof.name],cwd=folder,timeout=600,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                # The pinned drat-trim returns 1 for trivial UNSAT. Check
                # this case directly. A line containing only 0 terminates
                # an empty clause in the generated one-clause-per-line file.
                trivial = (r.returncode==1 and b'c trivial UNSAT' in r.stdout
                           and any(row.split()==[b'0'] for row in path.read_bytes().splitlines()[1:]))
                if (r.returncode and not trivial) or b's VERIFIED' not in r.stdout:
                    print(r.stdout[-1500:].decode(errors='replace'))
                    raise RuntimeError('unverified '+tag)
                print(tag,'DRAT verified',flush=True)
    print('All selected SAT checks passed.')
if __name__=='__main__':main()
