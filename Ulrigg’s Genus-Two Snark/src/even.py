"""Special parity case. Two disk generators, a direct check on every lifted graph.

Each row starts with a sphere record, p=0 and g the orbit at the fixed
eight. The two pairs represent the other two noncentral fixed points.
An equal pair denotes a fixed vertex of degree three in the quotient.
Distinct entries denote an oriented mark as in the girth-six search.
"""
from collections import Counter
from itertools import combinations
import argparse,gzip,hashlib,json,subprocess
from compare_spheres import read
from lift import Sphere
from liftcheck import check_matching
from maps import ROOT,OUT,check,trace,audit,graph_ok
from run import BIN,exe

LIMIT=28
PATH=OUT/'parity-spheres.gz'

def generate(build):
    BIN.mkdir(exist_ok=True)
    names=[]
    if build:
        subprocess.run(['rustc','--edition','2021','-O','-C','overflow-checks=on',
            str(ROOT/'src'/'tait.rs'),'-o',exe('tait')],check=True)
    for name in ('sphere','fans'):
        tag='even_'+name
        if build:
            subprocess.run(['rustc','--edition','2021','-O','-C','overflow-checks=on',
                '--cfg','even_cap',str(ROOT/'src'/(name+'.rs')),'-o',exe(tag)],check=True)
        target=BIN/f'{tag}.txt'
        with target.open('wb') as f,(OUT/f'{tag}.log').open('wb') as g:
            subprocess.run([exe(tag),str(LIMIT)],check=True,stdout=f,stderr=g)
        names.append(target)
    return names

def compare(paths):
    S,count=read(paths[0],2)
    check((S,count)==read(paths[1]))
    for tag in ('even_sphere','even_fans'):
        with (OUT/f'{tag}.log').open() as log:
            for k in range(4,LIMIT+1):
                i,_,a,b=map(int,log.readline().split())
                check(i==k and count[k,2]==a and not b)
    print('canonical sets identical',len(S),flush=True)
    return count

def adjacent_cases(r,faces):
    """Undo the cone at either five. Return both orientations.

    Triangles of the punctured torus are represented by their three
    incident faces in the cubic map. The site is the last map vertex.
    """
    tri=[set() for _ in r]
    for i,f in enumerate(faces):
        for j in f:tri[j].add(i)
    rim=tri.pop()
    check(len(rim)==4 and all(len(t)==3 for t in tri))
    low=sorted(i for i in rim if len(faces[i])==4)
    high=sorted(rim-set(low))
    check(len(low)==len(high)==2)
    a,b=len(faces),len(faces)+1
    for y,u in [low,low[::-1]]:
        fan=[t for t in tri if y in t]
        check(len(fan)==3 and not any(u in t for t in fan))
        for p,v in [high,high[::-1]]:
            (c,)=next(t for t in fan if p in t)-{y,p}
            (d,)=next(t for t in fan if v in t)-{y,v}
            check(len({p,u,v,c,d,y})==6 and {y,c,d} in fan)
            T=[t for t in tri if y not in t]+[{b,c,p},{b,p,u},{a,b,u},{a,u,v},{a,v,d}]
            mates={}
            for i,t in enumerate(T):
                for e in combinations(sorted(t),2):
                    mates.setdefault(e,[]).append(i)
            n=len(T)
            for j,(i,k) in enumerate([(a,b),(b,c),(c,d),(d,a)]):
                mates[tuple(sorted([i,k]))].append(n+j%2)
            edges=[(n,n+1),*mates.values()]
            G=[[] for i in range(n+2)]
            for i,j in edges:
                G[i].append(j);G[j].append(i)
            for t in G:t.sort()
            graph_ok(G)
            yield G

def check_word(y,word):
    check(word.startswith('!') and len(word)==len(y)+1 and set(word[1:])<=set('012'))
    mate=[y[i][int(t)] for i,t in enumerate(word[1:])]
    check_matching(y,mate)

def color(path):
    rows=[]
    for line in path.read_bytes().splitlines():
        s=Sphere(line,even=True)
        r,y=s.lift()
        fixed=s.fixed|{s.g}
        if any(u in fixed and v in fixed for u,v in s.E):continue
        for g in [y,*adjacent_cases(r,trace(r))]:
            rows.append(' '.join(str(a) for row in g for a in row))
    words=subprocess.check_output([exe('tait')],input=('\n'.join(rows)+'\n').encode()).splitlines()
    check(len(words)==len(rows))
    return iter(words)

def verify(path=None,count=None):
    out=OUT/'parity.json'
    stats=Counter();types=Counter();n=big=tail=invalid=0
    digest=hashlib.sha256()
    produce=path is not None
    if produce:words=color(path)
    with gzip.GzipFile(filename=str(PATH),mode='wb' if produce else 'rb',mtime=0) as data:
        if produce:
            stream=((line.strip(),b'') for line in path.read_bytes().splitlines())
        else:
            stream=(line.strip().split(b'|',1) for line in data)
        for raw,word in stream:
            s=Sphere(raw,even=True)
            check(4<=s.n<=LIMIT)
            r,y=s.lift()
            check(len(y)==4*s.n-6+2*s.f)
            m=audit(r)
            fixed=s.fixed|{s.g}
            if any(u in fixed and v in fixed for u,v in s.E):
                check(m['genus']==1 and not m['weak'])
                if produce:
                    data.write(raw+b'|fixed-edge\n')
                else:
                    check(word==b'fixed-edge')
                digest.update(raw+b'|fixed-edge\n')
                stats[s.n]+=1
                invalid+=1
                continue
            check(m['genus']==1 and m['weak'],raw)
            faces=trace(r)
            check(Counter(map(len,faces))==Counter({4:2,8:1,6:len(y)//2-3}),raw)
            graph_ok(y)
            cases=[y,*adjacent_cases(r,faces)]
            if produce:
                word=b'|'.join(next(words) for g in cases)
                data.write(raw+b'|'+word+b'\n')
            records=word.decode().split('|')
            check(len(records)==len(cases)==5)
            for i,g in enumerate(cases):
                check_word(g,records[i])
                big+=records[i].startswith('!')
            types[s.f]+=1
            digest.update(raw+b'|'+word+b'\n')
            stats[s.n]+=1
            n+=1
            tail+=int(1 in s.singular)
            if produce and n%250==0:print(n,'spheres colored',flush=True)
    doc=dict(limit=LIMIT,generated=n+invalid,fixed_edges=invalid,checked=n,graphs=5*n,types=[types[i] for i in range(3)],tail_at_second_end=tail,direct=big,
             sha256=digest.hexdigest(),by_vertices={str(i):stats[i] for i in range(4,LIMIT+1)})
    if produce:
        check(all(count[i,2]==stats[i] for i in range(4,LIMIT+1)))
        out.write_text(json.dumps(doc,indent=1)+'\n')
    else:
        check(doc==json.loads(out.read_text()))
    print(doc,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--build',action='store_true')
    ap.add_argument('--generate',action='store_true')
    ap.add_argument('--cached',action='store_true')
    a=ap.parse_args()
    if a.build or a.generate or a.cached:
        paths=generate(a.build) if not a.cached else [BIN/'even_sphere.txt',BIN/'even_fans.txt']
        verify(paths[0],compare(paths))
    else:verify()
