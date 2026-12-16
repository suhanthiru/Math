"""Replay the entire proof twice and create a receipt tied to the proof bytes.
Run after build_lean.py. For a standalone check see pure.py instead.
"""
import argparse, ast, gzip, hashlib, json, subprocess, sys, time, os
from collections import Counter
from pathlib import Path

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def proof_files(path):
    return {f.name:digest(f) for f in sorted(path.glob('*.json.gz'))}

def run(base,cmd,log):
    t=time.monotonic()
    with subprocess.Popen(cmd, cwd=base, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding='utf-8', errors='replace',
                          env=dict(os.environ,PYTHONUTF8='1')) as proc,log.open('w',encoding='utf-8') as out:
        for row in proc.stdout:
            print(row,end='',flush=True)
            print(row,file=out,end='',flush=True)
        if proc.wait()!=0:
            raise SystemExit('Replay failed. See '+log.name)
    return round(time.monotonic()-t,2)
def main():
    base=Path(__file__).resolve().parent
    p=argparse.ArgumentParser()
    p.add_argument('--directory',type=Path,default=base/'certified')
    p.add_argument('--exe',type=Path,default=base/'local'/'replay.exe')
    p.add_argument('--receipt',type=Path,default=base/'receipts')
    p.add_argument('--table',action='store_true',help='Update LaTeX counts on success')
    a=p.parse_args()
    root=a.directory.resolve()
    target=a.receipt.resolve()
    target.mkdir(exist_ok=True)
    before=proof_files(root)
    if len(before)!=87:raise SystemExit('Need exactly 87 compressed proofs.')
    python=[sys.executable,'-I','-S','-u']
    seconds_py=run(base,python+['pure.py','--directory',str(root)],target/'python.txt')
    seconds_lean=run(base,python+['lean_replay.py','--directory',str(root),'--exe',str(a.exe.resolve())],
                     target/'lean.txt')
    if before!=proof_files(root):raise RuntimeError('Proof directory changed during a replay')
    lean={}
    for row in (target/'lean.txt').read_text().splitlines():
        if row.startswith('PASS '):
            _,code,n=row.split()
            if code in lean:raise ValueError('Duplicate Lean key')
            lean[code]=int(n)
    data={}
    by_shape={t:Counter() for t in ('1224','1233','2223','Total')}
    for row in (target/'python.txt').read_text().splitlines():
        if not row.startswith('T'):continue
        code,rest=row.split(' ',1)
        detail,sha=rest.rsplit(' ',1)
        stats=ast.literal_eval(detail)
        name=code+'.json.gz'
        if code in data or sum(stats.values())!=lean.get(code):raise ValueError('Replay disagreement')
        if hashlib.sha256(gzip.decompress((root/name).read_bytes())).hexdigest()!=sha:raise ValueError('Hash mismatch')
        data[code]={'steps':stats,'sha256':sha,'gzip_sha256':before[name]}
        by_shape[''.join(sorted(code[1:5]))].update(stats)
        by_shape['Total'].update(stats)
    if set(data)!=set(lean) or len(data)!=87:raise ValueError('Incomplete replay')
    manifest={'cases':data,'statistics':by_shape,'python_seconds':seconds_py,'lean_seconds':seconds_lean,
              'source_sha256':{n:digest(base/n) for n in
                 ['Kernel.lean','Semantics.lean','Interpretation.lean','Document.lean','Pattern.lean','Replay.lean',
                  'Bottom.lean','BottomReplay.lean','Perturb.lean','Seven.lean','Wider.lean','Progress.lean','Masks.lean','Exchange.lean',
                  'pure.py','lean_replay.py','build_lean.py','replay_all.py']}}
    (target/'manifest.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
    if a.table:
        rows=[r'\newcommand{\proofcounts}{%']
        for key,c in by_shape.items():
            if key=='Total':rows.append(r'\midrule')
            label='Total' if key=='Total' else '$'+','.join(key)+'$'
            rows.append(' & '.join([label]+[f'{c[t]:,}' for t in 'FMAR'])+r'\\')
        (base/'evidence.tex').write_text('\n'.join(rows+['}'])+'\n')
    print('PASS. Both replays agree on all 87 refutations.',sum(by_shape['Total'].values()),'steps.')

if __name__=='__main__':
    main()
