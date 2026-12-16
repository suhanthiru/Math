"""Four-corner collar reduction. No input graph list or external dependencies.

Uses primal vertex labels in the two disk tests and path propagation for
the interfaces that can wind around a handle. Pairing test by GF(2) rank.
The Rust audit instead colors dual networks and traces a ribbon surface.
"""
from functools import cache
from itertools import permutations, product
from hashlib import sha256
from pathlib import Path
import json, argparse, subprocess, gzip
from maps import OUT,check
from run import build,exe
C=(1,2,3)
K=(0,1,2,3)

@cache
def words(n):
    def rec(prefix,m,total):
        if len(prefix)+1==n:
            if 0<total<=m+1:
                yield prefix+(total,)
            return
        for x in range(1,min(m+1,3)+1):
            yield from rec(prefix+(x,),max(m,x),total^x)
    return tuple(rec((),0,0))

def renamed(w):
    d={}
    return tuple(d.setdefault(c,len(d)+1) for c in w)

def pack(w):
    return sum(x<<(2*i) for i,x in enumerate(w))

def labelled(W):
    return {pack(p[x-1] for x in w) for w in W for p in permutations(C)}

def intersection_rank(chords):
    rows=[]
    for i,j in chords:
        x=sum((int(i<k<j)^int(i<l<j))<<t for t,(k,l) in enumerate(chords))
        for y in rows:
            x=min(x,x^y)
        if x:
            rows.append(x)
            rows.sort(reverse=True)
    return len(rows)

def obstruction(w,live,torus):
    """0 means that all three switch tests succeed. Work on labelled words."""
    def test(positions,orbit,chords):
        if not positions:
            return not torus or len(chords)<4 or intersection_rank(chords)<=2
        i=positions[0]
        for k,j in enumerate(positions[1:],1):
            mask=(d<<(2*i)) | (d<<(2*j))
            more=tuple(v^mask for v in orbit)
            if all(u in live for u in more) and test(positions[1:k]+positions[k+1:],
                                                      orbit+more,chords+((i,j),)):
                return True
        return False
    for d in C:
        positions=tuple(i for i,c in enumerate(w) if c!=d)
        if not test(positions,(pack(w),),()):
            return d
    return 0

def coords(w):
    v=[0]
    for x in w:v.append(v[-1]^x)
    check(v.pop()==0)
    return v

def inner(w):
    v=coords(w)
    opts=[set(K)-{v[i%8],v[(i+1)%8],v[(i+2)%8]} for i in range(0,8,2)]
    return not any(a!=b and b!=c and c!=d and d!=a and a^b^c^d
                   for a,b,c,d in product(*opts))

def arc(w,L):
    """Boundary of the extra fan strip runs from r_7 through r_{k}.
    Visit all possible labels on the k swallowed vertices."""
    v=coords(w)
    opts=[]
    start=0
    for d in L:
        end=start+d
        opts.append(set(K)-set(v[start:end+1]))
        start=end
    for t in product(*opts):
        path=(v[0],)+t+(v[start],)
        y=tuple(a^b for a,b in zip(path,path[1:]))
        if all(y):
            u=y+w[start:]
            yield u[1:]+u[:1]

def kink(w):
    # r1 = r5. After the two triangles at it the only inputs used here
    # are the four untouched letters and the two extra triangle sides.
    p,q,s,r,t,u=w
    for i in C:
        for j in C:
            if i!=s and j!=u:
                yield (j^u,i,p,q,i^s,j,r,t)

def chain(side):
    for a in C:
        c=a
        for d in side:
            c^=d
            if not c:break
        if c:yield (a,c)

def spike(w,L):
    for i,j in chain(w[1:L+1]):
        for a,b in chain(w[L+2:]):
            for c in C:
                yield (c,j,w[0],i,c,b,w[L+1],a)

def chord(w,i,j,a,b,h,k):
    # Traversing each fan from the next to the previous ring vertex,
    # the chord is spoke h of a intervals and k of b intervals.
    s=h+b-k-1
    t=k+a-h-1
    m=s-1+j-i-2
    for d in C:
        x=w[:h-1]+(d,)+w[h-1:s-1]
        y=w[m:m+k-1]+(d,)+w[m+k-1:m+t-1]
        for f,g in chain(x):
            for z,u in chain(y):
                r=(f,)+w[s-1:m]+(g,z)+w[m+t-1:]+(u,)
                yield r[8-i:]+r[:8-i]

def configurations():
    yield 'fixed',6,False,kink,()
    for L in (1,2):
        yield f'spike{L}',2*L+2,False,spike,(L,)
    for L in [(2,2,2),(2,2,2,2,2)]:
        yield f'arc{len(L)}',sum(L)+7-len(L),len(L)>3,arc,(L,)
        for i in range(len(L)):
            for j in range(i+2,len(L)):
                a=L[i]+(0<i<len(L)-1)+1
                b=L[j]+(0<j<len(L)-1)+1
                for h,k in product(range(1,a),range(1,b)):
                    if h+b-k==2 or k+a-h==2:continue
                    yield f'c{len(L)}-{i}{j}-{h}{k}',a+b,False,chord,(i,j,a,b,h,k)

def pretty(w):
    return ''.join(map(str,w))

def run(save,audit):
    report={}
    records=[]
    def solve(label,n,allowed,torus=False):
        universe=words(n)
        W={w for w in universe if allowed(w)}
        live=labelled(W)
        ranks={w:'-' for w in universe if w not in W}
        stages=[len(W)]
        # Simultaneous deletion, retaining one reason per removed word.
        while W:
            reject={}
            for w in sorted(W):
                d=obstruction(w,live,torus)
                if d:reject[w]=d
            if not reject:break
            for w,d in reject.items():
                ranks[w]=str(3*(len(stages)-1)+d)
            W-=reject.keys()
            live-=labelled(reject)
            stages.append(len(W))
        for w in W:ranks[w]='+'
        check(len(ranks)==len(universe))
        body=' '.join(ranks[w] for w in universe)
        report[label]={'n':n,'total':len(universe),'torus':torus,'stages':stages,
                       'digest':sha256(body.encode()).hexdigest()}
        records.append(f'{label} {n} {body}\n')
        if not label.startswith('c'):print(label,n,stages,flush=True)
        return W
    S=solve('base',8,inner)
    check(len(S)==141)
    for tag,n,torus,fn,args in configurations():
        def test(w):
            return all(renamed(u) in S for u in fn(w,*args))
        check(not solve(tag,n,test,torus),tag)
    report['kernel']=sorted(map(pretty,S))
    rec=''.join(records).encode()
    table=OUT/'collar.json'
    data=OUT/'collar.gz'
    if save:
        OUT.mkdir(exist_ok=True)
        table.write_text(json.dumps(report,indent=1)+'\n')
        data.write_bytes(gzip.compress(rec,mtime=0))
    else:
        check(json.loads(table.read_text())==report)
        check(gzip.decompress(data.read_bytes())==rec)
    print(len(records),'finite tests',len(rec),'uncompressed bytes',sha256(rec).hexdigest(),flush=True)
    if audit:
        build(['collar'])
        subprocess.run([exe('collar')],input=rec,check=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--audit',action='store_true')
    a=parser.parse_args()
    run(a.write,a.audit)
