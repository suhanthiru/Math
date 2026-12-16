"""Generate the two exact sums from the three-cycle proof in the note.

A Counter stores nonnegative multiplicities of primitive slacks, with
every slack interpreted as right minus left by emit_bounds.decode.
The final check expands the original inequalities without using this proof.
"""
from collections import Counter
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from emit_bounds import X, Y, load

I={1,2,3}
V="0111"
U="ABCDEFGH"
H="ABH"
T=["ACEG","ACDFH","ABEFH","ABDGH"]
E={(0,1):"B",(0,2):"D",(0,3):"F",(1,2):"G",(1,3):"E",(2,3):"C"}
def third(i,j):
    k,=I-{i,j}
    return k
def point(*slots):
    return ''.join(str(slots.count(i)) for i in range(4))
def P(i,j):return point(i,i,j)
def Q(i,j):return point(0,0,i,i,j)
def S(i,j):return point(0,0,i,j)
def R(j):return point(j,*([i for i in sorted(I-{j})]*2))
def a(i,x):
    return [(x,T[i])]+([(x,H)] if i!=1 else [])
def single(*v):return Counter(v)
def cap(x,c):return 'hi_'+x+'_'+c
def zero(x,c):return 'lo_'+x+'_'+c
def pin(x,c):return 'cover_'+x+'_'+c
def order(x,w,c):return 'le_'+x+'_'+w+'_'+c

def missing(w,i,j,lower):
    """Sum ≤ 1 on the indicated masses missing edge ij at the word w."""
    e=E[tuple(sorted((i,j)))]
    f=single('upper_'+w,pin(w,e))
    omitted={s for s in Y if e not in s}
    for x,s in lower:
        omitted.remove(s)
        f[order(x,w,s)]+=1
    for s in sorted(omitted):f[zero(w,s)]+=1
    return f

def direct(i,j):
    """b_ij - a_i(S_ij) ≥ 0."""
    p=P(i,j)
    return (single(pin(p,E[tuple(sorted((i,j)))]),cap(p,U))+
            missing(Q(i,j),0,i,[(p,T[0])]+a(i,S(i,j))))

def pair(i,j):
    """b_ij + b_ji - 1 ≥ 0."""
    s=S(i,j)
    f=single(pin(s,'H'),cap(s,U),cap(s,T[third(i,j)]))
    if 1 not in (i,j):f[zero(s,H)]+=1
    return f+direct(i,j)+direct(j,i)

def column(j):
    """1 - b_ij - b_kj ≥ 0."""
    i,k=sorted(I-{j})
    return missing(R(j),i,k,[(P(i,j),T[k]),(P(k,j),T[i])])

def cycle(triples):
    """2 minus the sum of three directed b values is nonnegative."""
    f=single(pin(V,'H'),cap(V,U),zero(V,H))
    for i,j in triples:
        k=third(i,j)
        f+=missing(R(j),i,k,[(P(i,j),T[k])]+a(i,V))
    return f

def mult(f,k):
    return Counter({tag:z*k for tag,z in f.items()})

def certificate():
    # For u=b12, the two cycles sum to 3u and 3(1-u), respectively.
    # Express the correction using nonnegative coefficients only.
    lo=(cycle([(2,1),(3,2),(1,3)])+mult(pair(1,2),3)+pair(2,3)
        +mult(pair(1,3),2)+mult(column(1),2)+column(3))
    hi=(cycle([(1,2),(2,3),(3,1)])+mult(pair(2,3),2)+pair(1,3)
        +mult(column(2),2)+column(3))
    assert {t.split('_')[1] for t in lo+hi}==set(X)
    return dict(lower=lo,upper=hi)

if __name__=='__main__':
    path=Path('certificates/T8_interval.json')
    proof=certificate()
    if '--write' in sys.argv:
        path.write_text(json.dumps(proof,indent=2)+'\n',encoding='utf8')
    if load(path)!=proof:raise ValueError('different arithmetic certificate')
    print('Both sums match the three-cycle proof.')
