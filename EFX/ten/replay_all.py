"""Replay the entire proof twice and create a receipt tied to the proof bytes.
Run after build_lean.py. For a standalone check see pure.py instead.
"""
import argparse, ast, gzip, hashlib, json, subprocess, sys, time, os
from collections import Counter
from pathlib import Path

def digest(p):
    with p.open('rb') as fp:
        return hashlib.file_digest(fp,'sha256').hexdigest()
def uncompressed(p):
    sha=hashlib.sha256()
    with gzip.open(p,'rb') as fp:
        for chunk in iter(lambda:fp.read(1024**2),b''):
            sha.update(chunk)
    return sha.hexdigest()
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
def compare(root,before,log_py,log_lean):
    lean={}
    for row in (log_lean).read_text().splitlines():
        if row.startswith('PASS '):
            _,code,n=row.split()
            if code in lean:raise ValueError('Duplicate Lean key')
            lean[code]=int(n)
    data={}
    by_shape={t:Counter() for t in ('1224','1233','2223','Total')}
    for row in (log_py).read_text().splitlines():
        if not row.startswith('T'):continue
        code,rest=row.split(' ',1)
        detail,sha=rest.rsplit(' ',1)
        stats=ast.literal_eval(detail)
        name=code+'.json.gz'
        if code in data or sum(stats.values())!=lean.get(code):raise ValueError('Replay disagreement')
        if uncompressed(root/name)!=sha:raise ValueError('Hash mismatch')
        data[code]={'steps':stats,'sha256':sha,'gzip_sha256':before[name]}
        by_shape.setdefault(''.join(sorted(code[1:5])),Counter()).update(stats)
        by_shape['Total'].update(stats)
    if not data.keys() <= lean.keys() or len(data)!=len(before):raise ValueError('Incomplete replay')
    return data,by_shape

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
    moves=target/'moves.json.gz'
    groups=[('certified',root,['pure.py','--directory',str(root),'--moves',str(moves)],87),
            ('preliminary',base/'preliminary',['earlier.py'],15),
            ('direct',base/'direct',['pure.py','--direct'],173)]
    before={name:proof_files(folder) for name,folder,_,_ in groups}
    sources=['pure.py','earlier.py','lean_replay.py','build_lean.py','replay_all.py']
    sources+=sorted(p.name for p in base.glob('*.lean'))
    hashes={n:digest(base/n) for n in sources}
    binary_hash=digest(a.exe.resolve())
    for name,_,_,n in groups:
        if len(before[name])!=n:raise ValueError('Incomplete '+name)
    python=[sys.executable,'-I','-S','-u']
    timing={}
    for name,_,cmd,_ in groups:
        timing[name]=run(base,python+cmd,target/(name+'_python.txt'))
    log=target/'lean.txt'
    seconds_lean=run(base,python+['lean_replay.py','--ledger','--directory',str(root),
                         '--exe',str(a.exe.resolve())],log)
    rows=log.read_text().splitlines()
    if not any(row.startswith('Passed all 275 files,') for row in rows):
        raise ValueError('Missing coverage check')
    keys=[row.split()[1] for row in rows if row.startswith('PASS ')]
    used=set()
    extras={}
    for name,folder,_,_ in groups:
        if before[name]!=proof_files(folder):raise ValueError('Changed '+name)
        group,by=compare(folder,before[name],target/(name+'_python.txt'),log)
        if used.intersection(group):raise ValueError('Duplicate proof')
        used.update(group)
        if name=='certified':
            data,by_shape=group,by
            seconds_py=timing[name]
        else:
            extras[name]={'cases':group,'statistics':by['Total'],'python_seconds':timing[name]}
    if set(keys)!=used or len(keys)!=275:raise ValueError('Incomplete cross-check')
    if hashes!={n:digest(base/n) for n in sources} or binary_hash!=digest(a.exe.resolve()):
        raise ValueError('A verifier changed during replay')
    manifest={'cases':data,'additional':extras,'statistics':by_shape,'python_seconds':seconds_py,'lean_seconds':seconds_lean,
              'source_sha256':hashes,'moves_sha256':digest(moves),'binary_sha256':binary_hash,'coverage':True}
    (target/'manifest.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
    if a.table:
        (base/'moves.json.gz').write_bytes(moves.read_bytes())
        rows=[r'\newcommand{\proofcounts}{%']
        for key,c in by_shape.items():
            if key=='Total':rows.append(r'\midrule')
            label='Total' if key=='Total' else '$'+','.join(key)+'$'
            rows.append(' & '.join([label]+[f'{c[t]:,}' for t in 'FMAR'])+r'\\')
        (base/'evidence.tex').write_text('\n'.join(rows+['}'])+'\n')
    print('PASS. Both replays agree on 87 residual refutations with',sum(by_shape['Total'].values()),'steps,')
    print('and 188 additional proofs with',sum(sum(e['statistics'].values()) for e in extras.values()),'steps.')

if __name__=='__main__':
    main()
