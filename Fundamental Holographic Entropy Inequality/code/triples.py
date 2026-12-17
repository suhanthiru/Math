#!/usr/bin/env python3
"""Exhaustive local triples with the nine T8 pins. See TRIPLES.md.

No GPU, Python packages, solver or network required. Normal exit of an
individual shard does not establish the global bound. Use 'audit' with
all shards of the same partition, binary and input. An interruption leaves
the last completed batch in the same directory.
"""
from pathlib import Path
import argparse, ctypes as ct, gzip, hashlib, itertools as it, json, math, os
import random, struct, sys, time
from array import array
ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT/'code')]
from verify_t8 import L,R,Q,PARTIES,pin,check,enumerate_words,ROOT as CERT
from encode import terms,vertices
U = ct.c_uint64
I = ct.c_int
COLUMNS = 13
MAGIC = b'T8TRP1\0\0'
MASK64 = (1<<64)-1
def sha(data):return hashlib.sha256(data).hexdigest()
def source_hash():
    return sha((ROOT/'code/triples.c').read_bytes()+Path(__file__).read_bytes())
def twice(y):
    z = 0
    while y:
        b = y & -y
        z |= 3 << (2*(b.bit_length()-1))
        y -= b
    return z
def wide(seq):
    result=array('Q')
    for y in seq:result.extend((y&MASK64,y>>64))
    return result
def prepare(path):
    check(not path.exists(),'use a fresh output file')
    X = array('Q')
    tables=[]
    offset=0
    for k in range(0,len(L),9):
        part=L[k:k+9]
        table=[]
        for j in range(1<<len(part)):
            b=offset
            v=0
            for g,(_,w) in enumerate(part):
                if (j>>g)&1:v|=((1<<w)-1)<<b
                b+=w
            table.append(v)
        tables.append(table)
        offset=b
    a,b,c=tables
    X.extend(a[x&511]|b[(x>>9)&511]|c[x>>18] for x in enumerate_words())
    Y=array('Q')
    for counts in vertices(terms(Q)[2],'unit'):
        u=0;shift=0
        for h,(_,w) in zip(counts,R,strict=True):
            check(0<=h<=w,'right count')
            u|=((1<<h)-1)<<shift
            shift+=w
        Y.append(u)
    check(len(X)==820608 and all(x<y for x,y in it.pairwise(X)) and X[-1]<1<<38,'inputs')
    check(len(Y)==len(set(Y))==10435 and max(Y)<1<<50,'output universe')
    PX,PY=[array('Q',(pin(side,t,1) for t in PARTIES)) for side in (L,R)]
    with gzip.open(CERT/'T8.bits.gz','rb') as g:
        meta=json.loads(g.readline());body=g.read()
    check(meta['vector']==Q and meta['k']==2 and len(body)==13*len(X),'guide')
    G=wide(int.from_bytes(body[i:i+13],'little') for i in range(0,len(body),13))
    Z=wide(twice(y) for y in Y)
    with path.open('xb') as stream:
        stream.write(struct.pack('<8sQQQ',MAGIC,len(X),len(Y),len(PX)))
        for t in (X,Y,PX,PY,G,Z):t.tofile(stream)
    print('Packed',len(X),'inputs,',len(Y),'labels, SHA256',sha(path.read_bytes()),flush=True)
def read(path,oa=False):
    with path.open('rb') as g:
        magic,n,m,t=struct.unpack('<8sQQQ',g.read(32))
        check((magic,n,m,t)==(MAGIC,820608,10435,9),'input header')
        A=[]
        for k in (n,m,t,t,2*n,2*m):
            a=array('Q');a.fromfile(g,k);A.append(a)
        check(not g.read(1),'trailing bytes')
    if oa:
        X,Y,PX,PY,G,Z=A
        a=[i for i,x in enumerate(X) if not x&~PX[0]]
        b=[i for i,y in enumerate(Y) if not y&~PY[0]]
        check(len(a)==648 and len(b)==162,'interval control')
        return [array('Q',(X[i] for i in a)),array('Q',(Y[i] for i in b)),PX,PY,
                array('Q',(G[2*i+j] for i in a for j in (0,1))),
                array('Q',(Z[2*i+j] for i in b for j in (0,1)))]
    return A
def describe(A):
    n,m,t=map(len,A[:3])
    check([len(x) for x in A]==[n,m,t,t,2*n,2*m],'array lengths')
    return n,m,t
def load_library(file):
    lib=ct.CDLL(str(file.resolve()))
    lib.begin_triples.restype=ct.c_void_p
    lib.begin_triples.argtypes=[I,I,I]+[ct.c_void_p]*8
    lib.triple_rows.argtypes=[ct.c_void_p,I,I,I,ct.c_void_p,ct.c_void_p]
    lib.preferred_table.argtypes=[ct.c_void_p,ct.c_void_p]
    lib.preferred_table.restype=None
    lib.end_triples.argtypes=[ct.c_void_p]
    lib.end_triples.restype=None
    return lib
def ptr(a):return ct.c_void_p(a.buffer_info()[0])
def add(total,line):
    check(len(line)==COLUMNS and line[0]==1 and sum(line[6:11])==line[5],'invalid result record')
    for j,x in enumerate(line):
        if j<11:total[j]+=x
        else:total[j]^=x
def raw(lib,A):
    fail=(I*3)(-1,-1,-1);status=I(-99)
    obj=lib.begin_triples(*describe(A),*map(ptr,A),ct.byref(status),fail)
    n=len(A[0]);result=(U*(n*COLUMNS))()
    try:
        rc=status.value or lib.triple_rows(obj,0,1,n,result,fail)
        return rc,list(fail),[list(result[i:i+COLUMNS]) for i in range(0,len(result),COLUMNS)]
    finally:lib.end_triples(obj)
def brute(A):
    X,Y,PX,PY,_,_=A
    D=[[y for y in Y if all((y^b).bit_count()<=(x^a).bit_count() for a,b in zip(PX,PY))] for x in X]
    n=len(D)
    for k in (1,2,3):
        for ids in it.combinations(range(n),k):
            pairs=[(a,b,(X[ids[a]]^X[ids[b]]).bit_count()) for a,b in it.combinations(range(k),2)]
            if not any(all((v[a]^v[b]).bit_count()<=d for a,b,d in pairs)
                   for v in it.product(*(D[i] for i in ids))):
                return ids
    return None
def control(lib):
    # A reduced two-unit output and two unit outputs, with the same pins.
    def pack(x,y,px,py,g):
        return [array('Q',t) for t in [x,y,px,py]]+[wide(g),wide(twice(v) for v in y)]
    for y in ([0,3],list(range(4))):
        A=pack([1,3,7],y,[0,15],[0,3],[0,0,15])
        rc,ids,records=raw(lib,A)
        check(rc==(3 if len(y)==2 else 0),'toy triple')
        check((rc==0)==(brute(A) is None),'control brute force')
        if rc:check(set(ids)=={0,1,2},'minimal negative control')
        print('Three words, output universe',y,':',('feasible' if rc==0 else 'infeasible'))
    rng=random.Random(82173);counts=[0]*4
    for k in range(200):
        x=rng.sample(range(1,31),rng.randrange(3,9))
        y=rng.sample(range(16),rng.randrange(2,17))
        px=[0,31];py=[0,rng.randrange(16)]
        A=pack(x,y,px,py,[rng.randrange(256) for _ in x])
        rc,ids,records=raw(lib,A)
        check(rc in (0,1,2,3),'control status')
        bad=brute(A)
        check((rc==0)==(bad is None),'random brute force')
        if rc:
            relevant=set(ids[:rc])
            small=pack([x[i] for i in relevant],y,px,py,[0]*len(relevant))
            check(brute(small) is not None,'counterexample subset')
        else:
            total=[0]*COLUMNS
            for row in records:add(total,row)
            check(total[-2:]==[0,0],'repair symmetry')
        counts[rc]+=1
    print('Compared 200 small instances with brute force. Outcomes',counts)
def save(path,rec):
    tmp=path.with_suffix('.new')
    tmp.write_text(json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n',encoding='ascii')
    os.replace(tmp,path)
def filename(d,j,s):return d/f'row_{j:04}_of_{s:04}.json'
def header(a,N):
    return dict(version=1,words=N,shards=a.shards,interval=a.oa,
           data=sha(a.input.read_bytes()),sources=source_hash(),library=sha(a.lib.read_bytes()))
def run(a):
    start=time.monotonic();lib=load_library(a.lib)
    A=read(a.input,a.oa);N=len(A[0]);h=header(a,N)
    check(0<=a.shard<a.shards<=N and 1<=a.batch<=8192 and a.seconds>0,'arguments')
    count=len(range(a.shard,N,a.shards))
    a.dir.mkdir(exist_ok=True,parents=True)
    path=filename(a.dir,a.shard,a.shards)
    if path.exists():
        r=json.loads(path.read_text('ascii'))
        check(r['meta']==h and r['id']==a.shard and 0<=r['done']<=count and 'failure' not in r,'resume header')
        check(r['sum'][0]==r['done'] and r['sum'][1]==r['done']*(N-1),'resume counts')
    else:r=dict(meta=h,id=a.shard,done=0,sum=[0]*COLUMNS,max_degree=0,max_checks=0,samples=[],elapsed=0)
    if r['done']==count: print('Already complete',path);return 0
    fail=(I*3)(-1,-1,-1);status=I(-99)
    obj=lib.begin_triples(*describe(A),*map(ptr,A),ct.byref(status),fail)
    previous=r['elapsed']
    try:
        if status.value:raise RuntimeError(('initialization',status.value,list(fail)))
        if a.save_preferred:
            preferred=(ct.c_uint16*N)()
            lib.preferred_table(obj,preferred)
            file=a.dir/'preferred.bin'
            contents=bytes(preferred)
            if file.exists():check(file.read_bytes()==contents,'preferred labels differ')
            else:file.write_bytes(contents)
            print('Preferred label SHA256',sha(contents),flush=True)
        print('Initialized',N,'words in',round(time.monotonic()-start,3),'seconds',flush=True)
        print('Partition',a.shard,'of',a.shards,'rows',count,'resume at',r['done'],flush=True)
        while r['done']<count:
            if time.monotonic()-start>a.seconds or a.cap and r['done']>=a.cap:
                print('INCOMPLETE limit. No global conclusion.',flush=True)
                return 75
            first=a.shard+a.shards*r['done']
            q=min(a.batch,count-r['done'])
            if a.cap:q=min(q,a.cap-r['done'])
            result=(U*(q*COLUMNS))()
            rc=lib.triple_rows(obj,first,a.shards,q,result,fail)
            if rc:
                r['failure']=dict(code=rc,indices=list(fail),masks=[int(A[0][i]) for i in fail if 0<=i<N])
                save(path,r)
                print('Candidate requires independent check',r['failure'],flush=True)
                return 2
            for j in range(q):
                line=list(result[j*COLUMNS:(j+1)*COLUMNS]);add(r['sum'],line)
                check(line[1]==N-1 and 0<=line[2]<N,'row counts')
                r['max_degree']=max(r['max_degree'],line[2])
                r['max_checks']=max(r['max_checks'],line[5])
                if r['done']<2 or r['done']+1==count or r['done']%1024==0:
                    r['samples'].append([first+a.shards*j,line])
                r['done']+=1
            r['elapsed']=round(previous+time.monotonic()-start,3)
            save(path,r)
            if r['done']==count or r['done']<=a.batch or r['done']%(32*a.batch)==0:
                print('Complete rows',r['done'],'seconds',r['elapsed'],'totals',r['sum'][:11],flush=True)
        return 0
    finally:lib.end_triples(obj)
def audit(a):
    N=648 if a.oa else 820608
    h=header(a,N)
    check(1<=a.shards<=N,'partition count')
    total=[0]*COLUMNS
    for j in range(a.shards):
        path=filename(a.dir,j,a.shards)
        r=json.loads(path.read_text('ascii'))
        n=len(range(j,N,a.shards))
        check(r['meta']==h and r['id']==j and 'failure' not in r,'receipt')
        line=r['sum']
        check(r['done']==line[0]==n and line[1]==n*(N-1) and line[5]==sum(line[6:11]),'incomplete shard')
        check(len(line)==COLUMNS and all(type(x) is int and x>=0 for x in line),'counts')
        for k,x in enumerate(line):
            if k<11:total[k]+=x
            else:total[k]^=x
    check(total[:2]==[N,N*(N-1)] and total[-2:]==[0,0],'missing rows or asymmetric repairs')
    if not a.oa:check(total[2]==2*43591245,'preferred conflicts differ from previous run')
    print('Complete rows and directed pairs, repair checks and triple checks',total)
    print('All',math.comb(N,3),'triples covered on',('O-A interval' if a.oa else 'full realizable domain'))
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('command',choices=('prepare','control','run','audit'))
    ap.add_argument('--input',type=Path,default=Path('tmp/T8.triples'))
    ap.add_argument('--lib',type=Path,default=Path('tmp/triples.so'))
    ap.add_argument('--dir',type=Path,default=Path('tmp/shards'))
    ap.add_argument('--oa',action='store_true')
    ap.add_argument('--save-preferred',action='store_true',help='write preferred indices for independent spot checks')
    ap.add_argument('--shards',type=int,default=1)
    ap.add_argument('--shard',type=int,default=0)
    ap.add_argument('--batch',type=int,default=64)
    ap.add_argument('--cap',type=int,default=0)
    ap.add_argument('--seconds',type=int,default=7200)
    a=ap.parse_args()
    check(sys.byteorder=='little' and ct.sizeof(I)==4 and array('Q').itemsize==8 and ct.sizeof(ct.c_void_p)==8,'requires 64-bit little-endian')
    if a.command=='prepare':
        a.input.parent.mkdir(exist_ok=True,parents=True)
        prepare(a.input)
    elif a.command=='control':control(load_library(a.lib))
    elif a.command=='run':return run(a)
    else:audit(a)
    return 0
if __name__=='__main__':sys.exit(main())
