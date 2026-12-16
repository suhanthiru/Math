"""Replay all unconditional trees twice and check the coverage and digests."""
import argparse, gc, gzip, hashlib, csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from independent import extend_primal, replay

def one(pair):
    m, file = pair
    gc.disable()
    try:
        data=gzip.decompress(file.read_bytes())
        # threshold strictly exceeds EVERY count, so there are no extra
        # constraints or forced types. Root is the full nonnegative orthant.
        a=extend_primal.verify(data, 1, sum(m)+1)
        b=replay.verify(replay.read(data))
        if a!=b or a[0]!=m: raise ValueError((file,m,a,b))
        return (file.as_posix(), *m, *a[1:], hashlib.sha256(data).hexdigest())
    finally:
        gc.enable()
        gc.collect()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--record",action="store_true",help="write a fresh manifest if absent")
    args=p.parse_args()
    tasks=[]
    for n in range(4,21):
        expected=set()
        for c in range(1,n//3+1):
            for b in range(c,(n-c)//2+1):
                a=n-b-c
                m=(a,b,c)
                file=Path(f"certs{n}") / f"cert_n4_{a}_{b}_{c}.json.gz"
                tasks.append((m,file))
                expected.add(file)
        if set(Path(f"certs{n}").glob("*.json.gz"))!=expected:
            raise ValueError(f"missing or unexpected files for {n}")
    manifest=Path("manifest.tsv")
    rows=[["certificate","a","b","c","leaves","conditions","depth","sha256_decompressed"]]
    totals={}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for record in pool.map(one,tasks):
            file,a,b,c,l,k,d,h=record
            rows.append(list(map(str,record)))
            n=a+b+c
            count,L,K,D=totals.get(n,(0,0,0,0))
            totals[n]=(count+1,L+l,K+k,max(d,D))
            print(n, file, l,k,d,flush=True)
    if args.record:
        with manifest.open("x",newline="") as f:
            csv.writer(f,delimiter="\t",lineterminator="\n").writerows(rows)
    with manifest.open(newline="") as f:
        if list(csv.reader(f,delimiter="\t"))!=rows: raise ValueError("manifest mismatch")
    print("goods  trees  leaves  inequalities  depth")
    for n in totals: print(n,*totals[n])
    for low in [4,16]:
        print("PASS",low,"to 20",*(sum(x[i] for n,x in totals.items() if n>=low) for i in range(3)))
if __name__=='__main__': main()
