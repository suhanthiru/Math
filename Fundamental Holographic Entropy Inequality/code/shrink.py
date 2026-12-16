"""Local reductions and verified simplifications of entropy witnesses."""
from rank import *
from fractions import Fraction as F
import random,time

def clean(G,n,contract=None,drop=None):
    E={}
    def add(i,j,w):
        if i==j or not w:return
        key=tuple(sorted([i,j]))
        E[key]=E.get(key,F(0))+w
    for idx,(i,j,w) in enumerate(G['edges']):
        if drop==idx:continue
        if contract:
            a,b=contract
            if a<b:a,b=b,a
            assert a>n
            if i==a:i=b
            if j==a:j=b
        add(i,j,F(w))
    while True:
        dom=sorted(set(i for ij in E for i in ij if i>n))
        for a in dom:
            vals=[(u if a==v else v,w) for (u,v),w in E.items() if u==a or v==a]
            W=sum(w for i,w in vals)
            v,b=max(vals,key=lambda t:t[1])
            if 2*b<W and len(vals)>3:continue
            for i,w in vals:del E[tuple(sorted([a,i]))]
            if 2*b>=W:
                for i,w in vals:add(v,i,w)
            elif len(vals)==3:
                for (i,w),(j,z) in combinations(vals,2):add(i,j,(2*(w+z)-W)/2)
            break
        else:break
    names={i:i for i in range(n+1)}
    den=math.lcm(*(w.denominator for w in E.values()))
    d=math.gcd(*(int(w*den) for w in E.values())) or 1
    H=[]
    for (i,j),w in sorted(E.items()):
        H.append([names.setdefault(i,len(names)),names.setdefault(j,len(names)),int(w*den)//d])
    return dict(vertices=len(names),edges=H)
def minimize(g,n,v,p,limit=80,seed=0):
    now=time.monotonic();rng=random.Random(seed)
    def evaluate(H):
        r=flowcut(H,n)
        return sum(a*b for a,b in zip(r,v)),sum(a*b for a,b in zip(r,p))
    def size(H):return H['vertices'],len(H['edges']),sum(w for u,b,w in H['edges'])
    g=clean(g,n)
    print('start',size(g),evaluate(g),flush=True)
    def changes(H):
        l=list(enumerate(H['edges']))
        rng.shuffle(l)
        a=[clean(H,n,(i,j)) for _,(i,j,w) in l if j>n]
        b=[clean(H,n,drop=k) for k,_ in l]
        for k,(i,j,w) in l:
            if w>=2:
                E=H['edges'][:]
                E[k]=[i,j,w-1]
                b.append(clean(dict(edges=E),n))
        yield from sorted(a+b,key=lambda h:size(h)[:2])
    while time.monotonic()-now<limit:
        for h in changes(g):
            if time.monotonic()-now>limit:break
            if size(h)>=size(g):continue
            x,y=evaluate(h)
            if x==0 and y:
                print('smaller',size(h),x,y,flush=True);g=h
                break
        else:break
    return g

def run(t,seed=0):
    h=json.load(open('records/hip.json'))
    v=h[t.replace("p","'")]
    q=json.load(open(f'tmp/axis{t}'+('minus2' if t=='V7p' else 'plus2')+'.json'))
    p=[a-2*b for a,b in zip(q,v)]
    G=json.load(open(f'certificates/{t}_extra.json'))
    g=minimize(G,7,v,p,seed=seed)
    print(t,g,flush=True)
    Q=json.load(open(f'certificates/{t}_tight.json'))['graphs']+[g]
    R=check(Q,7,v)
    Path(f'tmp/{t}_small_{seed}.json').write_text(json.dumps(g))
    print(t,'PASS',flush=True)
if __name__=='__main__':
    for t in sys.argv[1:]:run(t)
