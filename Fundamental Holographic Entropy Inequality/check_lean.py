#!/usr/bin/env python3
"""Rebuild the Lean proofs from source with no old project oleans."""
import argparse
from pathlib import Path
import os, re, shutil, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {'propext','Classical.choice','Quot.sound'}
CORE = ['Interval','StarBounds','T8','Edges','Graph']
SUPPLEMENT = ['Half','Parity','Cancellation','Colors']
NATIVE = ['FourStars','Lifted']
REPORTS = {'T8':'T8.noIntegerContraction', 'Edges':'T8.doubled_edges_suffice',
           'Graph':'T8.graph_validity'}

def compare_supports():
    """Compare Lean's literal occurrence data with the standalone checker."""
    import ast
    from collections import Counter
    sys.path.insert(0,str(ROOT))
    from verify_t8 import PARTIES,L,R,check,pin
    src=(ROOT/'lean/T8.lean').read_text(encoding='utf-8')
    def entries(name):
        block=src.split('def '+name+' : List ',1)[1].split(':= ',1)[1].split('\n]',1)[0]
        return ast.literal_eval(re.sub(r'--[^\n]*','',block)+'\n]')
    def region(idx):
        check(all(0<=j<8 for j in idx),'terminal index')
        return ''.join(PARTIES[j] for j in idx)
    left=[(region(row),w) for row,w in entries('left')]
    right=[region(row) for row in entries('right')]
    check(left==L and Counter(right)==dict(R),'Lean support lists')
    # The table orders primitive output slots by cardinality and name.
    # Lean puts those containing A first. Both double each slot in place.
    stored=[s for s,w in R for _ in range(w)]
    order=sorted(range(50),key=lambda i:'A' not in stored[i])
    check([stored[j] for j in order]==right,'output permutation')
    for t in PARTIES:
        q=pin(R,t,2)
        moved=sum(((q>>(2*j))&3)<<(2*i) for i,j in enumerate(order))
        check(moved==pin([(s,1) for s in right],t,2),'doubled output pin')
    print('Lean and Python supports, output permutation and pins agree.',flush=True)

def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',default=os.environ.get('LEAN_BIN','lean'),
                   help='Lean 4 executable (tested with 4.36.0)')
    p.add_argument('--supplement',action='store_true',
                   help='also check the other kernel proofs in the large package')
    p.add_argument('--bitvectors',action='store_true',
                   help='also run the two optional native bv_decide checks')
    args = p.parse_args()
    compare_supports()
    lean = shutil.which(args.lean)
    if not lean:
        p.error('Lean executable missing. Use --lean /path/to/lean')
    # Make the version and the checker scope visible.
    lean = str(Path(lean).absolute())
    subprocess.run([lean,'--version'],check=True,cwd=ROOT)
    path = str(Path(lean).parent)+os.pathsep+os.environ.get('PATH','')
    names = CORE + (SUPPLEMENT if args.supplement else []) + (NATIVE if args.bitvectors else [])
    (ROOT/'tmp').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/'tmp') as d:
        env = dict(os.environ, LEAN_PATH=d, PATH=path)
        for name in names:
            print('Checking',name,flush=True)
            target = str(Path(d)/(name+'.olean'))
            r = subprocess.run([lean,'-j','1','-o',target,name+'.lean'],
                cwd=ROOT/'lean',env=env,stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
            print(r.stdout,flush=True,end='')
            r.check_returncode()
            deps = re.findall(r'depends on axioms:\s*\[([^\]]*)\]',r.stdout)
            if 'sorryAx' in r.stdout or 'declaration uses' in r.stdout:
                raise ValueError('Incomplete proof in '+name)
            if name not in NATIVE:
                for report in deps:
                    extra = {a.strip() for a in report.split(',') if a.strip()} - STANDARD
                    if extra:
                        raise ValueError(f'Nonstandard axiom(s) in {name} {extra}')
            if name in REPORTS and ("'"+REPORTS[name]+"' depends on axioms" not in r.stdout or not deps):
                raise ValueError('Missing axiom report for '+REPORTS[name])
    print('Lean checks passed. The optional bit-vector proofs use a native checker.'
          if args.bitvectors else 'Lean checks passed using only standard axioms.')

if __name__=='__main__':
    run()
