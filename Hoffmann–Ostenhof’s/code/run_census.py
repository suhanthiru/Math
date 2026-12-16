"""Rebuild the graph6 tables. Run from the repository root. Uses only Python's stdlib."""
import argparse
import collections
import csv
import gzip
import hashlib
from pathlib import Path
import subprocess
import sys
import urllib.request

BASE = 'https://houseofgraphs.org/data/cubics/'
TMP, DATA = Path('tmp'), Path('data')
BINARY = TMP / ('census.exe' if sys.platform == 'win32' else 'census')
HEADER = ['source','n','rows','bip','nonbip_colorable','uncolorable',
          'min_white_nb','attain_nb','all_white_nb','no_white_cycle','black_cycle',
          'attempted_deletions','white','black']

def prep(download):
    TMP.mkdir(exist_ok=True)
    for row in (DATA/'inputs.txt').read_text().splitlines():
        name, size, sha = row.split()
        path = TMP/name
        if download and not path.exists():
            with urllib.request.urlopen(BASE + name,timeout=120) as f:
                path.write_bytes(f.read())
        plain = (gzip.decompress(path.read_bytes()) if name.endswith('.gz')
                 else path.read_bytes()).replace(b'\r\n', b'\n')
        if hashlib.sha256(plain).hexdigest()!=sha or plain.count(b'\n')!=int(size):
            raise ValueError(f'input digest/count mismatch {name}')
        yield name, int(size), plain

def summary(name, size, plain, raw, detailed):
    n = plain[0] - 63
    m = n*3//2
    dist = collections.Counter()
    nb = collections.Counter()
    bad = bip = bw = nw = count = pos = tot = 0
    hardest = []
    for rowid,(graph,line) in enumerate(zip(plain.splitlines(),raw.splitlines(),strict=True),1):
        g,b,d,f,s,w,k,*rest=line.decode('ascii').split('\t')
        if g.encode('ascii')!=graph or ord(g[0])-63!=n: raise ValueError('graph mismatch')
        count+=1
        if f=='-':
            bad+=1
            if b=='1': raise ValueError('uncolorable bipartite input')
            continue
        mask=int(s,16); r=mask.bit_count()
        if mask>>m or len(f)!=m or len(rest)!=(r if detailed else 0): raise ValueError('bad result')
        tot+=m;pos+=r
        dist[(int(b),r)]+=1
        if b=='1': bip+=1
        else:
            if not nb or r<min(nb): hardest=[]
            if not nb or r<=min(nb):
                if len(hardest)<12: hardest.append((name,rowid,g,r,f,s))
            nb[r]+=1
        bw+=int(k);nw+=1-int(w)
    if count!=size: raise ValueError('line count mismatch')
    lo=min(nb,default=None)
    a=[name,n,count,bip,sum(nb.values()),bad,lo,nb[lo],nb[m],nw,bw,tot,pos,tot-pos]
    return a,[(name,b,r,c) for (b,r),c in sorted(dist.items())],hardest

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--download',action='store_true',help='fetch any missing inputs')
    p.add_argument('--from-tables',action='store_true',help='use recorded g6 and results, no web or Rust')
    p.add_argument('--witness-limit',type=int,default=16,help='keep deletion flows through this order')
    args=p.parse_args()
    tables=DATA/'tables'
    tables.mkdir(exist_ok=True)
    meta=[HEADER]; hist=[['source','bip','white','count']]
    hard=[['source','line_1_based','graph6','white','initial','mask_hex']]
    if args.from_tables:
        def saved():
            for line in (DATA/'inputs.txt').read_text().splitlines():
                name,size,h=line.split()
                raw=gzip.decompress((tables/(name+'.tsv.gz')).read_bytes())
                plain=b''.join(x.split(b'\t',1)[0]+b'\n' for x in raw.splitlines())
                if hashlib.sha256(plain).hexdigest()!=h: raise ValueError(name)
                yield name,int(size),plain,raw
        seq=saved()
    else:
        def replay():
            for name,size,plain in prep(args.download):
                cmd=[str(BINARY),'--check']
                if plain[0]-63<=args.witness_limit: cmd.append('--witness')
                raw=subprocess.run(cmd,input=plain,capture_output=True)
                if raw.returncode:
                    print(raw.stderr.decode('utf-8','replace'),file=sys.stderr)
                    raw.check_returncode()
                yield name,size,plain,raw.stdout.replace(b'\r\n',b'\n')
        seq=replay()
    print(*HEADER,flush=True)
    for name,size,plain,raw in seq:
        a,b,c=summary(name,size,plain,raw,plain[0]-63<=args.witness_limit)
        print(*a,flush=True)
        meta.append(a);hist.extend(b);hard.extend(c)
        if not args.from_tables:
            with (tables/(name+'.tsv.gz')).open('wb') as out:
                with gzip.GzipFile(filename='',fileobj=out,mode='wb',compresslevel=6,mtime=0) as gz:
                    gz.write(raw)
    for name,rows in [('summary',meta),('histogram',hist),('few_white',hard)]:
        with (DATA/(name+'.csv')).open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(rows)

if __name__=='__main__':main()
