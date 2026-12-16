"""Cross-check complete rooted outputs as exact multisets, without hashes for equality.

For a simple oriented triangulated sphere the ordered root dart determines
an isomorphism completely. Read faces in breadth-first order starting there.
"""
from maps import check, OUT
from run import BIN,exe
from collections import Counter
import argparse, subprocess, json, hashlib

def code(swap,n,f,p,g,marks,ts):
    around={}
    for a,b,c in ts:
        around[a,b]=c
        around[b,c]=a
        around[c,a]=b
    check(len(around)==3*len(ts))
    x,y=int(swap),int(not swap)
    labels={x:0,y:1}
    stack=[(x,y),(y,x)]
    record=bytearray((n,f))
    for a,b in stack:
        if (a,b) not in around:
            continue
        c=around.pop((a,b))
        check(around.pop((b,c))==a and around.pop((c,a))==b)
        labels.setdefault(c,len(labels))
        record.extend((labels[a],labels[b],labels[c]))
        stack.append((c,b));stack.append((a,c))
    check(not around and len(labels)==n)
    record.extend((labels[p],labels[g] if f==2 else 0))
    for e in sorted((labels[u],labels[v]) for u,v in marks):
        record.extend(e)
    return bytes(record)

def read(path,tests=0):
    seen=set()
    counts=Counter()
    for raw in path.open('rb'):
        n,f,p,g,*data=map(int,raw.split())
        arrows=list(zip(data[:2*f:2],data[1:2*f:2]))
        faces=list(zip(data[2*f::3],data[2*f+1::3],data[2*f+2::3]))
        check(len(faces)==2*n-4)
        k=code(False,n,f,p,g,arrows,faces)
        check(k not in seen,'rooted repetition')
        seen.add(k)
        counts[n,f]+=1
    if tests:
        check(len(seen)>0)
        for src in path.open('rb'):
            n,f,p,g,*data=map(int,src.split())
            arrows=list(zip(data[:2*f:2],data[1:2*f:2]))
            faces=list(zip(data[2*f::3],data[2*f+1::3],data[2*f+2::3]))
            if tests&1:
                check(code(True,n,f,p,g,arrows,faces) in seen,'root reversal')
            if tests&2:
                check(code(False,n,f,p,g,arrows,[t[::-1] for t in faces]) in seen,'reflection')
    return seen,counts

def compare(n):
    sa,ca=read(BIN/f'sphere{n}.txt',3)
    sb,cb=read(BIN/f'fans{n}.txt')
    check(sa==sb and ca==cb,'rooted sphere enumeration differs')
    sha=hashlib.sha256()
    for s in sorted(sa):
        sha.update(s)
    for prefix in ('sphere','fans'):
        with (OUT/f'{prefix}{n}.log').open() as log:
            for k in range(4,n+1):
                i,_,a,b=map(int,log.readline().split())
                check(k==i and ca[k,2]==a and ca[k,3]==b)
    doc=dict(spheres=len(sa),canonical_sha256=sha.hexdigest(),
             f2=sum(a for (n,f),a in ca.items() if f==2),f3=sum(a for (n,f),a in ca.items() if f==3),
             root_reversal=True,reflection=True)
    (OUT/f'compare{n}.json').write_text(json.dumps(doc,indent=1)+'\n')
    print(doc,flush=True)

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('n',type=int)
    arg.add_argument('--generate',action='store_true')
    args=arg.parse_args()
    n=args.n
    if args.generate:
        with (BIN/f'fans{n}.txt').open('wb') as f,(OUT/f'fans{n}.log').open('wb') as log:
            subprocess.run([exe('fans'),str(n)],stdout=f,stderr=log,check=True)
    compare(n)
