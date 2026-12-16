"""Run Lean's verified token checker on the bottom-four extension proof."""
from pathlib import Path
import argparse, gzip, hashlib, json, subprocess, sys, tempfile, time
HERE = Path(__file__).resolve().parent
def run(exe,proof,controls):
    start = time.monotonic()
    tmp = HERE/'local'
    tmp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=tmp,prefix='bottom-') as folder:
        raw = gzip.decompress(proof.read_bytes())
        doc = json.loads(raw)
        path = Path(folder)/'token.json'
        path.write_bytes(raw)
        out = subprocess.check_output([exe,path],text=True).strip()
        if out != 'PASS bottom4 '+str(len(doc['lines'])):
            raise ValueError('wrong Lean count')
        print(out,hashlib.sha256(raw).hexdigest(),'seconds',round(time.monotonic()-start,2),flush=True)
        if controls:
            def reject(data):
                path.write_text(json.dumps(data,separators=(',',':')),encoding='ascii')
                p=subprocess.run([exe,path],capture_output=True)
                if p.returncode==0:raise ValueError('corrupted block proof accepted')
            # The unmodified proof above is the positive control. Invalid records are
            # inserted into a valid proof, shifting all later line references.
            rows=doc['lines']
            reject({'bottom':4,'lines':rows[:-1]})
            for r in rows:
                if r[0]=='R':r[2]=[k+1 for k in r[2]]
            variants=[['M','00000123',0], ['F',[9000001]], ['A',[7]], ['R',[],[0]]]
            for r in variants:
                reject({'bottom':4,'lines':[r]+rows})
            print('Rejected',len(variants)+1,'malformed or incomplete token proofs.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--exe',type=Path,default=HERE/'local'/'bottom.exe')
    p.add_argument('--proof',type=Path,default=HERE/'corollaries'/'bottom4.json.gz')
    p.add_argument('--controls',action='store_true')
    a=p.parse_args()
    run(a.exe.resolve(),a.proof,a.controls)
