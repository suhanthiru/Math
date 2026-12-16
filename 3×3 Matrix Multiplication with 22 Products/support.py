"""Zero and nonzero propagation for variable coefficients on Laderman supports.
Over any field. Each basic monomial uses one coordinate from each factor.
"""
import json
from itertools import product,combinations
from pathlib import Path
from collections import Counter

S=json.loads(Path(__file__).with_name("laderman.json").read_text())
goal={81*(3*i+j)+9*(3*j+k)+3*i+k for i,j,k in product(range(3),repeat=3)}
def prepare(s):
    terms=[[] for _ in range(729)]
    for h,t in enumerate(s):
        for i,j,k in product(*[[i for i,v in enumerate(w) if v] for w in t]):
            terms[81*i+9*j+k].append((1<<(27*h+i))|(1<<(27*h+9+j))|(1<<(27*h+18+k)))
    return terms

def proof(terms,zero):
    active=0
    cert=[]
    while True:
        state=(active,zero)
        for p,w in enumerate(terms):
            ok=[mask for mask in w if not zero&mask]
            if p in goal and not ok:
                return cert+[(p,'missing')]
            if len(ok)!=1:continue
            m=ok[0]
            new=m&~active
            if p in goal and new:
                cert.append((p,'nonzero',new))
                active |= new
            elif p not in goal:
                if new==0: return cert+[(p,'extra')]
                if new.bit_count()==1:
                    zero|=new
                    cert.append((p,'zero',new))
        if state==(active,zero): return None

def minimal(terms,cert):
    active=set(p for p,*_ in cert)
    for p,*_ in reversed(cert):
        if p not in active: continue
        if proof_sparse(terms,active-{p}): active.remove(p)
    assert proof_sparse(terms,active)
    return sorted(active)

def proof_sparse(terms,ids):
    active=zero=0
    while True:
        state=(active,zero)
        for p in ids:
            ok=[m for m in terms[p] if not zero&m]
            if p in goal and not ok: return True
            if len(ok)!=1:continue
            new=ok[0]&~active
            if p in goal: active|=new
            elif not new:return True
            elif new.bit_count()==1:zero|=new
        if state==(active,zero):return False

def decode(p):
    return (p//81,p//9%9+9,p%9+18)

def required(j,p):
    return sum(1<<(27*j+x) for x in decode(p))

def baseline(s):
    return sum(1<<(j*27+9*k+i) for j,t in enumerate(s) for k,w in enumerate(t)
               for i,f in enumerate(w) if f)

def flattening(terms):
    # Find a fixed 3 by 3 minor in a flattening that can only use two terms.
    # Unlike a numerical rank test we also allow arbitrary entries below
    # the diagonal, since these do not change the determinant.
    from itertools import permutations
    ids=[{(m.bit_length()-1)//27 for m in w} for w in terms]
    for axis,step in enumerate((81,9,1)):
        coord=lambda p:(p//step)%9
        cells=[p for p in sorted(goal) if len(ids[p])<=2]
        for x,y,z in permutations(cells,3):
            if len({coord(x),coord(y),coord(z)})!=3:continue
            if len(ids[x]|ids[y]|ids[z])>2:continue
            off=[q+step*(coord(p)-coord(q)) for p,q in ((x,y),(x,z),(y,z))]
            if not goal.isdisjoint(off):continue
            core=[x,y,z]+off
            if len(set.union(*(ids[p] for p in core)))<=2:
                return core
    return None

def split_refutes(terms,active=0,vanish=0,depth=3):
    # Split an undecided coordinate. A vanishing sum with one known
    # nonzero summand needs at least one other nonzero summand.
    while True:
        state=(active,vanish)
        choices=[]
        for p,w in enumerate(terms):
            opts=[m for m in w if m&vanish==0]
            nz=[m for m in opts if (m&~active)==0]
            free=[m&~active for m in opts if m&~active]
            if (p in goal and not nz) or (p not in goal and len(nz)==1):
                if not free: return True
                if len(free)==1:active|=free[0]
                else:choices.extend(free)
            if p not in goal and not nz and len(free)==1 and free[0].bit_count()==1:
                vanish|=free[0]
        if state==(active,vanish):break
    if not depth or not choices:return False
    x=min(choices,key=int.bit_count)
    bit=x&-x
    return (split_refutes(terms,active|bit,vanish,depth-1) and
            split_refutes(terms,active,vanish|bit,depth-1))

def search(drop,budget):
    s=S[:drop]+S[drop+1:]
    initial=baseline(s)
    nodes={}
    def visit(flags):
        if flags in nodes:return
        size=flags.bit_count()
        used=initial|flags
        mat=[[[int((used>>(j*27+k*9+i))&1) for i in range(9)] for k in range(3)] for j in range(22)]
        terms=prepare(mat)
        cert=proof(terms,0)
        core=minimal(terms,cert) if cert else flattening(terms)
        if not core and split_refutes(terms):
            core=list(range(729))
        if not core:
            nodes[flags]=[]
            return
        nodes[flags]=core
        if size>=budget: return
        for p in core:
            for j in range(22):
                extra=required(j,p)&~used
                if extra and size+extra.bit_count()<=budget:
                    visit(flags|extra)
    visit(0)
    return nodes

if __name__=='__main__':
    import sys
    budget=int(sys.argv[1])
    if not __debug__: raise RuntimeError("run without -O")
    assert proof(prepare(S),0) is None and not split_refutes(prepare(S))
    checked=unresolved=0
    for i in range(23):
        nodes=search(i,budget)
        left=sum(not v for v in nodes.values())
        checked+=len(nodes)
        unresolved+=left
        print('drop',i+1,'nodes',len(nodes),'root',nodes[0],'unresolved',left,flush=True)
    print('total nodes',checked,'unresolved',unresolved)
    if unresolved: raise SystemExit(1)
