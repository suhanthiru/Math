"""Fetch and verify selected files from the pinned BonnData release (CC BY 4.0)."""
import argparse,hashlib,json,subprocess
from pathlib import Path

def manifest():
    obj=json.loads(Path("refs/bonndata.json").read_text(encoding='utf8'))
    for record in obj["data"]["latestVersion"]["files"]:
        r=record["dataFile"]
        yield r["filename"],r

def check(r,p):
    digest=r['checksum']
    h=hashlib.new(digest["type"].lower())
    with p.open('rb') as f:
        for block in iter(lambda:f.read(2**20),b''):h.update(block)
    if p.stat().st_size!=r['filesize'] or h.hexdigest()!=digest['value']:
        raise ValueError(('checksum',p))
    print(r['id'],p,h.hexdigest(),'OK',flush=True)

def get(name,offline):
    r=dict(manifest())[name]
    target=Path('.work' if name.endswith('.7z') else 'data')/name
    target.parent.mkdir(exist_ok=True)
    if not target.exists() and not offline:
        url=f"https://bonndata.uni-bonn.de/api/access/datafile/{r['id']}"
        subprocess.run(['curl','-fsSL','--retry','2',url,'-o',str(target)],check=True)
    check(r,target)
    if name.endswith('.7z'):
        import py7zr
        plain=target.stem+'.txt'
        with py7zr.SevenZipFile(target,mode='r') as ar:
            if ar.getnames()!=[plain]:raise ValueError(ar.getnames())
            if not (Path('data')/plain).exists():ar.extract(path='data',targets=[plain])
        with (Path('data')/plain).open('rb') as f:
            h=hashlib.sha256()
            for bytes_ in iter(lambda:f.read(2**20),b''):h.update(bytes_)
        print('unpacked',plain,'SHA-256',h.hexdigest(),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('names',nargs='*')
    p.add_argument('--offline',action='store_true')
    p.add_argument('--list',action='store_true')
    opts=p.parse_args()
    if opts.list:
        for name,r in manifest():print(r['id'],name,r['filesize'],r['checksum']['value'])
    else:
        names=opts.names or (['README.txt']+[f'vertices{n}.txt' for n in range(6,13)]
                         +[f'half_integral_vertices{n}.txt' for n in range(6,14)]+['vertices13.7z'])
        for name in names:get(name,opts.offline)
