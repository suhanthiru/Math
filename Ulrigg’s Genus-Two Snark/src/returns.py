"""Run both finite-state proofs for returns through length four.

--write builds and saves both transcripts. The default rebuilds both and
compares every entry. --records checks the two transcripts without Rust.
"""
from collections import defaultdict
from itertools import combinations
import argparse
import subprocess
from run import ROOT, OUT, BIN, exe, check

names = ('short', 'return_audit')
header = 'r j left right core shapes end_pairs live relations tests failures'.split()

def root_set():
    # A third generation by placements of the left advances.
    ans = set()
    for r in range(1, 5):
        for j in range(3):
            for n in range(3, r+j+1):
                for m in range(3, r+5-j):
                    key = (r, j, n, m)
                    if n == m:
                        ans.update((key+(0,), key+(1,)))
                    for pos in combinations(range(n+m), n):
                        w = ''.join('1' if t in pos else '0' for t in range(n+m))
                        if '1'*n in w+w:
                            continue
                        orbit = [s[i:]+s[:i] for s in (w,w[::-1]) for i in range(len(s))]
                        ans.add(key+(int(min(orbit),2),))
    return ans

def parse(raw):
    lines = raw.decode('ascii').splitlines()
    check(lines[0].split()==header)
    table = {}
    for line in lines[1:]:
        row = tuple(map(int,line.split()))
        check(len(row)==len(header) and row[:5] not in table)
        shapes, ends, live, rel, tests, err = row[5:]
        check(not err and shapes>=live>=0 and tests>=ends>=0 and rel>=live)
        check((bool(live),bool(rel),bool(tests)) == (bool(ends),)*3)
        table[row[:5]]=row[5:]
    return table

def compute(name):
    BIN.mkdir(exist_ok=True)
    subprocess.run(['rustc','--edition','2021','-O','-C','overflow-checks=on',
                    str(ROOT/'src'/(name+'.rs')),'-o',exe(name)],check=True)
    return subprocess.check_output([exe(name)]).replace(b'\r\n',b'\n')

def verify(records=False, write=False):
    check(not (records and write))
    OUT.mkdir(exist_ok=True)
    tables=[]
    expect=root_set()
    for name in names:
        path = OUT/(name+'.tsv')
        raw = path.read_bytes() if records else compute(name)
        tab = parse(raw)
        check(expect==tab.keys(),(name,len(expect),len(tab)))
        if write:
            path.write_bytes(raw)
        else:
            check(tab==parse(path.read_bytes()))
        tables.append(tab)
    totals = defaultdict(lambda:[0]*9)
    for key in sorted(expect):
        x,y = [t[key] for t in tables]
        check(x[:3]==y[:3],(key,x,y))
        v = (1,int(x[1]>0))+x[:5]+y[3:5]
        k = key[:2]
        totals[k]=[a+b for a,b in zip(totals[k],v)]
    print('r j bases nonempty shapes pairs live relations tests audit_relations audit_tests')
    for ij,values in totals.items():
        print(*ij,*values)
    print('sum',*map(sum,zip(*totals.values())))
    # Emit a table suitable for direct inclusion in the paper.
    rows=[r'\begin{tabular}{ccrrrrr}',r'\toprule',
          r'$r$&$j$&Starts&States&Terminal pairs&Tests I&Tests II\\\midrule']
    for (r,j),v in totals.items():
        rows.append('&'.join(map(str,(r,j,v[0],v[2],v[3],v[6],v[8])))+r'\\')
    v=list(map(sum,zip(*totals.values())))
    rows.append(r'\midrule')
    rows.append(r'\multicolumn{2}{l}{Total}&'+'&'.join(map(str,(v[0],v[2],v[3],v[6],v[8])))+r'\\')
    rows.extend([r'\bottomrule',r'\end{tabular}'])
    tex='\n'.join(rows)+'\n'
    path=ROOT/'manuscript'/'returncounts.tex'
    if write:
        path.write_text(tex,encoding='utf-8')
    else:
        check(path.read_text(encoding='utf-8')==tex)
    return totals

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--records',action='store_true')
    args=p.parse_args()
    verify(**vars(args))
