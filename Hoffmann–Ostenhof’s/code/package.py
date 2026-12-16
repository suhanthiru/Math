"""Build and read back the compact and full research supplements.

Run from the project root after compiling output/pdf/removable.pdf.
The dated archive metadata do not use the host's current time. The
packager copies the already compiled PDF and compressed tables intact.
"""
from hashlib import sha256
from pathlib import Path
import argparse, re, zipfile

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'output'
LOGS="""census extra matchings replay_complete cuts four_ports factors frames
checked_weights five_trees trees ladders five_growth five_rerun inverse cayley
odd_layers return_layers ring13 ring14 path_rank walks walks_audit structures
intervals lean_complete theta777 theta777_fit fourteen path_mod double expand reconnect
six_pole six_trees six_check expand_snarks high_girth partner small_shores
shore_catalogue double_path permutation perm_lift white_stars four_glue paired transversals planes eight parallel
pair_words pair_audit""".split()

def require(ok,*context):
    if not ok:raise ValueError(context)

def files(full):
    fixed=['README.md','LITERATURE.md','output/pdf/removable.pdf',
           'lean/README.md','lean/lean-toolchain','lean/lake-manifest.json']
    groups=['paper/*.tex','code/*.rs','code/*.py','experiments/*.py',
            'experiments/*.rs','experiments/*.md','lean/*.lean','lean/*.lrat',
            'certificates/*.txt','certificates/*.txt.gz','certificates/*.json','certificates/*.json.gz',
            'data/*.txt','data/*.csv']
    items=set(fixed)
    for pat in groups:
        names={f.relative_to(ROOT).as_posix() for f in ROOT.glob(pat)}
        require(names,'empty pattern',pat)
        items.update(names)
    for log in LOGS:
        items.add('logs/'+log+'.txt')
    for name in ('release_check2','verified_release','verified_final','release_latest','verified_latest','verified_complete','release_full','release_final'):
        p=ROOT/'logs'/(name+'.txt')
        if p.exists() and 'All requested checks passed.' in p.read_text(encoding='utf-8-sig'):
            items.add('logs/'+p.name)
    expected=set()
    for manifest in ('inputs.txt','extra_inputs.txt'):
        for s in (ROOT/'data'/manifest).read_text().splitlines():
            t=s.split()[0]
            n=int(re.search(r'\d+',t).group(0))
            if n<=16 or full:expected.add('data/tables/'+t+'.tsv.gz')
    require(len(expected)==(20 if full else 7),'wrong tables',expected)
    items.update(expected)
    for name in sorted(items):
        f=ROOT/name
        require(f.is_file() and f.stat().st_size>0,'missing or empty',name)
        data=f.read_bytes()
        if name.startswith('logs/'):
            s=data.decode('utf-8-sig')
            # Keep the commands portable and remove local absolute path prefixes.
            s=re.sub(r'(?im)^> .*?python\.exe -B .*?[\\/]code[\\/]','> python -B code/',s)
            s=re.sub(r'(?im)^> rustc --edition=2021 -O .*?[\\/]code[\\/]([^ ]+) -o .*?[\\/]tmp[\\/]([^ ]+)$',
                     r'> rustc --edition=2021 -O code/\1 -o tmp/\2',s)
            s=s.replace(str(ROOT),'[root]').replace(str(Path.home()),'[home]')
            data=s.replace('\r\n','\n').encode('utf-8')
        if not name.endswith(('.pdf','.gz','.lrat')):
            require(str(ROOT).encode() not in data and str(Path.home()).encode() not in data,
                    'possible absolute path',name)
        yield name,data

def build(full):
    name='removable-research' if full else 'removable-proof'
    dest=OUT/(name+'.zip')
    entries=[]
    def put(z,path,raw):
        i=zipfile.ZipInfo('removable/'+path,(2026,12,15,0,0,0))
        i.create_system=3
        i.external_attr=0o100644<<16
        mode=zipfile.ZIP_STORED if path.endswith(('.gz','.pdf')) else zipfile.ZIP_DEFLATED
        z.writestr(i,raw,compress_type=mode,compresslevel=None if mode==zipfile.ZIP_STORED else 9)
    with zipfile.ZipFile(dest,'w',allowZip64=True) as z:
        for path,raw in files(full):
            entries.append(sha256(raw).hexdigest()+'  '+path+'\n')
            put(z,path,raw)
        put(z,'SHA256SUMS',''.join(entries).encode('ascii'))
    verify(dest)
    print(name,len(entries),'files',dest.stat().st_size,'bytes',flush=True)
    return dest

def verify(p):
    with zipfile.ZipFile(p) as z:
        require(z.testzip() is None,'CRC mismatch')
        lines=z.read('removable/SHA256SUMS').decode('ascii').splitlines()
        require(len(z.namelist())==len(lines)+1==len(set(z.namelist())),'duplicates')
        for row in lines:
            h,s=row.split('  ',1)
            require(sha256(z.read('removable/'+s)).hexdigest()==h,'digest',s)

def digest(p):
    with p.open('rb') as f:
        h=sha256()
        while b:=f.read(1<<20):h.update(b)
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compact',action='store_true',help='build just the proof archive')
    args=p.parse_args()
    a=build(False)
    if args.compact:return
    b=build(True)
    lines=''.join(digest(f)+'  '+f.relative_to(OUT).as_posix()+'\n'
                  for f in (OUT/'pdf/removable.pdf',a,b))
    (OUT/'SHA256SUMS').write_bytes(lines.encode('ascii'))
    print(lines,end='')

if __name__=='__main__':main()
