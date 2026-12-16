"""Low-order check on the complete map sets, and local truth tables."""
from itertools import product
from run import BIN, ROOT, OUT, exe, check
from triang import seeds, build, PUBLISHED
from hashlib import sha256
import json, argparse, subprocess

def normalized(w):
    names={a:i+1 for i,a in enumerate(dict.fromkeys(w))}
    return tuple(names[x] for x in w)

def local():
    # Test all possible words on a local four-cycle and five-cycle.
    k=[1,2,3]
    def row(*w):return set(w)=={1,2,3}
    counts={}
    for word in product(k,repeat=4):
        a,b,c,d=word
        flip=any(row(a,d,m) and row(b,c,m) for m in k)
        cross=any(row(a,c,m) and row(b,d,m) for m in k)
        diag=any(row(a,b,m) and row(c,d,m) for m in k)
        if diag:
            check(flip==(a==c) and cross==(a!=c))
            check(cross==(b!=d))
            counts['flip' if flip else 'cross']=counts.get('flip' if flip else 'cross',0)+1
    supports=[set(),set()]
    for w in product(k,repeat=5):
        if normalized(w)!=w:continue
        cp,pu,ul,ld,dc=w
        def cone(x):
            start=x
            for u in w:
                x^=u
                if x==0:return False
            return x==start
        wheel=any(cone(x) for x in k)
        def expanded(bu,au):
            bp=pu^bu;al=ul^au
            bc=cp^bp;ad=ld^al;ab=bu^au
            m=ab^dc
            return (row(cp,bp,bc) and row(pu,bp,bu) and row(ul,au,al) and
                    row(ld,al,ad) and row(ab,bu,au) and row(ab,dc,m) and row(bc,ad,m))
        opened=any(expanded(i,j) for i in k for j in k)
        pos=''.join(str(i) for i,x in enumerate(w) if w.count(x)==1)
        if wheel:supports[0].add(pos)
        if opened:supports[1].add(pos)
        if wheel:check(opened==(w.count(dc)==1))
    check(supports[0]==set('01 04 12 23 34'.split()))
    check(supports[1]==set('02 04 13 14 24 34'.split()))
    return dict(four=counts,cone=sorted(supports[0]),opening=sorted(supports[1]))

def rooted(rows,a,b,flip):
    # Number flags by the order in which we visit their triangles,
    # independently of the two vertex-based Rust codes.
    step={(x,y):r[(i+flip)%len(r)] for x,r in enumerate(rows) for i,y in enumerate(r)}
    pending=[(a,b)]
    number={a:0,b:1}
    seen=set()
    word=bytearray()
    for x,y in pending:
        if (x,y) in seen:continue
        z=step[x,y]
        check(z not in (x,y) and step[y,z]==x and step[z,x]==y)
        for i,j in ((x,y),(y,z),(z,x)):
            check((i,j) not in seen)
            seen.add((i,j))
            pending.append((j,i))
            if i not in number:number[i]=len(number)
            word.append(number[i])
    check(len(number)==len(rows) and len(seen)==6*len(rows))
    return bytes(word)

def key(line,n):
    size,data=line.split()
    rows=[tuple(x-97 for x in r) for r in data.split(b',')]
    check(len(rows)==int(size)==n)
    for x,row in enumerate(rows):
        check(len(row)==len(set(row))>=5 and x not in row)
        check(all(x in rows[y] for y in row))
    hi=max(map(len,rows))
    # Root only in positions of maximum (tail degree, head degree).
    flags=[(i,j) for i,r in enumerate(rows) if len(r)==hi for j in r]
    mx=max(len(rows[y]) for x,y in flags)
    return min(rooted(rows,x,y,d) for x,y in flags if len(rows[y])==mx for d in [-1,1])

def sets(n,rebuild):
    raw=seeds()
    previous=None
    for name,opt in [('triang',3),('independent',3)]:
        if rebuild:build(name)
        # Option 1 checks every intermediate map. In the independent
        # program it also disables the score and hitting-set shortcuts.
        r=subprocess.run([exe(name),str(n),str(opt)],input=raw,check=True,capture_output=True)
        data=r.stdout.splitlines()
        check(len(data)==PUBLISHED[n])
        current={key(line,n) for line in data}
        check(len(current)==len(data))
        if previous is not None:check(previous==current)
        previous=current
    return dict(n=n,count=len(previous),sha256=sha256(b''.join(sorted(previous))).hexdigest())

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--n',type=int,default=13)
    ap.add_argument('--no-build',action='store_true')
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--local',action='store_true')
    a=ap.parse_args()
    t=local()
    seeds()
    print(t,flush=True)
    if not a.local:
        b=sets(a.n,not a.no_build)
        out=OUT/f'trisets{a.n}.json'
        ans=dict(maps=b,tests=t)
        print(b,flush=True)
        if a.write:out.write_text(json.dumps(ans,indent=2)+'\n')
        else:check(json.loads(out.read_text())==ans)
