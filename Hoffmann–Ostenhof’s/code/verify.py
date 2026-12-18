"""Run offline verification. Default: pure Python, no external packages.

--extended tests the larger examples, local switches and all small cut cases
--lean builds the formal proofs with the toolchain in lean/lean-toolchain
--census rebuilds the Rust executables and checks all rows, including matchings through 22
--all selects the three options together
"""
import argparse
import csv
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]

def require(ok,*context):
    if not ok:raise ValueError(context)

def run(cmd,cwd=ROOT,**opts):
    print('>',*(str(x) for x in cmd),flush=True)
    return subprocess.run(cmd,cwd=cwd,check=True,**opts)

def python(cwd,script,*args):
    return run([sys.executable,'-B',ROOT/'code'/(script+'.py'),*args],cwd=cwd)

def compare(a,b):
    if a.name.endswith('.json.gz'):
        ok=json.loads(gzip.decompress(a.read_bytes()))==json.loads(gzip.decompress(b.read_bytes()))
    elif a.suffix=='.json':
        ok=json.loads(a.read_bytes())==json.loads(b.read_bytes())
    else:ok=a.read_bytes().replace(b'\r\n',b'\n')==b.read_bytes().replace(b'\r\n',b'\n')
    require(ok,'regeneration mismatch',a,b)

def totals():
    def rows(p):
        with (ROOT/'data'/p).open(encoding='ascii',newline='') as f:return list(csv.DictReader(f))
    data=rows('summary.csv')+rows('extra_summary.csv')
    require(len(data)==20,'input count')
    small=sorted([r for r in data if int(r['n'])<=22],key=lambda r:int(r['n']))
    large=[r for r in data if int(r['n'])>22]
    require([int(r['n']) for r in small]==list(range(4,23,2)))
    for r in small:
        n=int(r['n'])
        require(int(r['min_white_nb'])==({4:6,6:9}.get(n,n//2+6)) and int(r['attain_nb'])==1,r)
    def sumrow(S,k):return sum(int(r[k]) for r in S)
    for r in data:
        require(int(r['bip'])+int(r['nonbip_colorable'])+int(r['uncolorable'])==int(r['rows']),r)
        require(int(r['attempted_deletions'])==int(r['black'])+int(r['white'])==
                3*int(r['n'])//2*(int(r['rows'])-int(r['uncolorable'])),r)
        require(int(r['no_white_cycle'])==int(r['black_cycle'])==0,r)
    require(sumrow(small,'rows')==7875918 and sumrow(small,'bip')==5044)
    require(sumrow(small,'nonbip_colorable')==7710236 and sumrow(small,'uncolorable')==160638)
    require(sumrow(small,'attempted_deletions')==252834810 and sumrow(small,'white')==249103410)
    require(sumrow(small,'all_white_nb')==6194400)
    require(sumrow(large,'black')==0 and sumrow(large,'uncolorable')==0)
    require(sumrow(data,'rows')==8174451 and sumrow(data,'attempted_deletions')==273269175)
    matches=rows('matchings.csv')
    for field,z in {'perfect_matchings':330020536,'white_no_bicolored_chord':192388,
                    'white_no_chord':82762,'black_chord':252517,
                    'graphs_without_cycle_of_bicolored_chords':0}.items():
        require(sumrow(matches,field)==z,'matchings aggregate',field,z)
    pairs=rows('permutation.csv')
    for field,z in {'graphs':7875918,'nonhamiltonian_graphs':165215,'rows_checked':5396103,
                    'permutation_graphs':47019,'permutation_factors':51545,'even_pairs':24,
                    'cycles_missing_ends':519043,'nonzero_rows':144602,
                    'perfect_matchings':330020536,'disjoint_pairs':302128785,'colorable':7715280,
                    'single_pairs':816719705,'single_edges':182042143,'odd_gap_edges':175111864,
                    'zero_single':117,'zero_odd_gap':144,'trianglefree_colorable':1537678,
                    'tf_zero_single':0,'tf_zero_odd_gap':0,'tf_all_white_single':241053}.items():
        require(sumrow(pairs,field)==z,'permutation aggregate',field,z)
    require([int(r['tf_min_odd_gap']) for r in pairs]==[0,9,4,5,6,7,6,7,6,5])
    require(all(int(p['disjoint_pairs'])==3*int(m['tait_up_to_names']) and
                int(p['perfect_matchings'])==int(m['perfect_matchings']) and
                int(p['n'])==int(m['n']) for p,m in zip(pairs,matches,strict=True)))
    print('Summary totals agree. Complete table replay requires --census.',flush=True)

def verify_small(cwd,extended):
    for sub in ['certificates','lean','paper','data/tables']:
        (cwd/sub).mkdir(parents=True,exist_ok=True)
    for name in ['sharp.txt','positions.txt','basic.txt','obstruction14.txt','sign_walks.json.gz',
                 'frames_31.json','frames_47.json','path_mod.txt','fourteen.json',
                 'parallel.json','permutation_lift.json','reflection.txt']:
        shutil.copy(ROOT/'certificates'/name,cwd/'certificates')
    for script in ['check_weights','check_barrier','intervals','sign_walks','path_rank','path_mod',
                   'fourteen','parallel','reflection','lean_reflection','lean_table','lean_path','paper_table']:
        python(cwd,script)
    check=['certificates/path_rank.json','lean/Table.lean','lean/PositionsTable.lean',
           'lean/PathTable.lean','lean/ReflectionTable.lean','paper/compact.tex']
    for n in range(4,17,2):
        name=f'cub{n:02d}.g6.tsv.gz'
        path=ROOT/'data/tables'/name
        if not path.exists():raise FileNotFoundError(f'Missing {path}. See README for catalogue retrieval.')
        shutil.copy(path,cwd/'data/tables')
    for name in ['few_white.csv','extra_few_white.csv']:
        shutil.copy(ROOT/'data'/name,cwd/'data')
    for script in ['factors','ladders','reconnect','partner','high_girth','perm_lift']:
        python(cwd,script)
    check+=['certificates/'+s+'.json' for s in ['ladders','missing_any_chord','missing_even_chord']]
    check.append('certificates/reconnect.json')
    check.extend(['certificates/partner.json','certificates/partner32.json','certificates/high_girth.json'])
    totals()
    run([sys.executable,'-B',ROOT/'pace/audit.py',ROOT/'pace/control.json',
         '--check',ROOT/'pace/control-proof.json'],cwd=cwd)
    if extended:
        run([sys.executable,'-B',ROOT/'pace/review.py'],cwd=cwd)
        run([sys.executable,'-B',ROOT/'pace/near.py'],cwd=cwd)
        for path in (ROOT/'certificates').glob('paired_*.txt.gz'):
            shutil.copy(path,cwd/'certificates')
        python(cwd,'pair_words')
        for script in ['check_cuts','four_ports','cayley_example','black_trees','five_trees',
                       'odd_layers','return_layers','strip','six_pole','six_trees','lean_six',
                       'small_shores','shore_catalogue','four_glue','paired','transversals','planes','eight']:
            python(cwd,script)
        python(cwd,'check_structures','--max-n','16')
        python(cwd,'frames','--replay')
        python(cwd,'audit_walks')
        python(cwd,'inverse','--degree','7')
        python(cwd,'lean_pole')
        check.append('lean/Five.lean')
        check.extend(['lean/Six.lean','certificates/six_pole.json','certificates/six_trees.json.gz'])
        check+=['certificates/'+s+'.json' for s in ['boundaries','four_ports','cayley','inverse']]
        check.append('certificates/black_trees.json.gz')
        check.append('certificates/five_trees.json.gz')
        check.append('certificates/odd_layers.json.gz')
        check.append('certificates/return_layers.json.gz')
        check.append('certificates/strip.json')
        check.append('certificates/small_shores.json.gz')
        check.append('certificates/four_glue.json')
        check.append('certificates/paired.json.gz')
    for path in check:compare(cwd/path,ROOT/path)
    print('Regenerated files match the distributed copies.',flush=True)

def census(cwd,jobs):
    folder=cwd/'tmp'; folder.mkdir(exist_ok=True)
    ext='.exe' if sys.platform=='win32' else ''
    for program in ['census','matchings','digraph_test','six_check','permutation','pair_audit']:
        run(['rustc','--edition=2021','-O',ROOT/'code'/(program+'.rs'),'-o',folder/(program+ext)])
    if not (cwd/'certificates/six_trees.json.gz').exists():
        shutil.copy(ROOT/'certificates/six_trees.json.gz',cwd/'certificates')
    for path in (ROOT/'certificates').glob('paired_*.txt.gz'):
        shutil.copy(path,cwd/'certificates')
    run([sys.executable,'-B',ROOT/'pace/near.py','--rebuild'],cwd=cwd)
    exe=folder/('insert'+ext)
    run(['rustc','--edition=2021','-O',ROOT/'pace/insert.rs','-o',exe])
    ctrl=[sys.executable,'-B',ROOT/'pace/run.py','10']
    run([*ctrl,'0','--bin',exe],cwd=cwd)
    result=run([*ctrl,'collect'],cwd=cwd,stdout=subprocess.PIPE)
    require(json.loads(result.stdout)==json.loads((ROOT/'pace/control.json').read_bytes()),
            'insertion control mismatch')
    python(cwd,'pair_audit')
    python(cwd,'replay_six')
    test=run([folder/('digraph_test'+ext),'7'],stdout=subprocess.PIPE).stdout
    (cwd/'data/digraph_test.csv').write_bytes(test)
    compare(cwd/'data/digraph_test.csv',ROOT/'data/digraph_test.csv')
    for manifest in ['inputs.txt','extra_inputs.txt']:
        shutil.copy(ROOT/'data'/manifest,cwd/'data')
        for line in (ROOT/'data'/manifest).read_text().splitlines():
            table=line.split()[0]+'.tsv.gz'
            shutil.copy(ROOT/'data/tables'/table,cwd/'data/tables')
    python(cwd,'replay','--flows','--matchings','--jobs',str(jobs))
    compare(cwd/'data/matchings.csv',ROOT/'data/matchings.csv')
    python(cwd,'permutation')
    compare(cwd/'data/permutation.csv',ROOT/'data/permutation.csv')
    python(cwd,'white_stars')
    compare(cwd/'certificates/white_stars.json',ROOT/'certificates/white_stars.json')
    python(cwd,'run_census','--from-tables')
    python(cwd,'run_extra','--from-tables','--jobs',str(jobs))
    for prefix in ['','extra_']:
        for name in ['few_white','summary','histogram']:
            path='data/'+prefix+name+'.csv'
            compare(cwd/path,ROOT/path)
    print('All six census summaries and distributions agree.',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for opt in ['lean','census','extended','all']:p.add_argument('--'+opt,action='store_true')
    p.add_argument('--jobs',type=int,default=2)
    args=p.parse_args()
    if args.jobs<1:p.error('positive --jobs required')
    (ROOT/'tmp').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'tmp',prefix='verify-') as tmp:
        cwd=Path(tmp)
        verify_small(cwd,args.extended or args.all)
        if args.lean or args.all:run(['lake','build'],cwd=ROOT/'lean')
        if args.census or args.all:census(cwd,args.jobs)
    print('All requested checks passed.',flush=True)

if __name__=='__main__':main()
