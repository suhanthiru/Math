"""Streaming extension of run_census.py for the larger catalogues."""
from run_census import DATA,TMP,BINARY,BASE,HEADER,summary
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
from hashlib import sha256
from itertools import islice
import subprocess
import sys
import urllib.request

def chunks(f,recorded,hashfn):
    while True:
        data=b''.join(islice(f,10000)).replace(b'\r\n',b'\n')
        if not data: break
        orig=data if not recorded else b''.join(x.split(b'\t',1)[0]+b'\n' for x in data.splitlines())
        hashfn.update(orig)
        yield orig, data if recorded else None

def run_chunk(arg):
    plain,out=arg
    if out is None:
        out=subprocess.run([str(BINARY),'--check'],input=plain,stdout=subprocess.PIPE,check=True).stdout
    return plain,out

def stream(name,count,expected,args):
    output=DATA/'tables'/(name+'.tsv.gz')
    output.parent.mkdir(exist_ok=True)
    if not args.from_tables and args.download and not (TMP/name).exists():
        urllib.request.urlretrieve(BASE+name,TMP/name)
    src=output if args.from_tables else TMP/name
    agg=[0]*len(HEADER); agg[0]=name
    hist=Counter()
    priority=[]
    h=sha256()
    partial=TMP/(name+'.pending')
    out=None if args.from_tables else gzip.GzipFile(filename='',mode='wb',mtime=0,
             compresslevel=6,fileobj=partial.open('wb'))
    with gzip.open(src) as f, ThreadPoolExecutor(args.jobs) as pool:
        gen=chunks(f,args.from_tables,h)
        while batch:=list(islice(gen,2*args.jobs)):
            for plain,raw in pool.map(run_chunk,batch):
                a,b,c=summary(name,plain.count(b'\n'),plain,raw,False)
                agg[1]=a[1]
                c=[(nm,idx+agg[2],*fields) for nm,idx,*fields in c]
                for j in (2,3,4,5,8,9,10,11,12,13):agg[j]+=a[j]
                if a[6] is not None:
                    if not priority or a[6]<agg[6]:
                        agg[6]=a[6];agg[7]=0;priority=[]
                    if a[6]==agg[6]:
                        priority=(priority+c)[:12]
                        agg[7]+=a[7]
                for _,bi,r,k in b:hist[bi,r]+=k
                if out:out.write(raw)
            if agg[2]%200000<2*args.jobs*10000:print(name,agg[2],flush=True,file=sys.stderr)
    if out:out.close()
    if h.hexdigest()!=expected or agg[2]!=count:raise ValueError(name)
    if out:partial.replace(output)
    return agg,[(name,b,r,c) for (b,r),c in sorted(hist.items())],priority

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--download',action='store_true')
    p.add_argument('--from-tables',action='store_true')
    p.add_argument('--jobs',type=int,default=3)
    args=p.parse_args()
    TMP.mkdir(exist_ok=True)
    meta=[HEADER]; dist=[['source','bip','white','count']]
    hard=[['source','line_1_based','graph6','white','initial','mask_hex']]
    print(*HEADER,flush=True)
    for row in (DATA/'extra_inputs.txt').read_text().splitlines():
        name,count,expected=row.split()
        a,b,c=stream(name,int(count),expected,args)
        print(*a,flush=True)
        meta.append(a);dist.extend(b);hard.extend(c)
        for table,rows in [('summary',meta),('histogram',dist),('few_white',hard)]:
            with (DATA/('extra_'+table+'.csv')).open('w',newline='') as f:
                csv.writer(f,lineterminator='\n').writerows(rows)

if __name__=='__main__': main()
