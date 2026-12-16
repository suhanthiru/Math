"""Self-contained replay path using the published Python Gram checker and census.
No optimizer, Rust, numerical library, precomputed host file, or network required.
Run with python -I -B verify.py from the project directory, without -O.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import json, sys, types

assertion_required=__debug__
if not assertion_required: raise RuntimeError('Please enable assertions.')
F=10**12
C=10**11
D=63*10**18
T=D*F**2
WC=T//(105*C)
HC=T//(7*720*10**6*F)
assert WC*105*C == HC*7*720*10**6*F == T

def published():
    path=Path('correia/verify_turan_3graph.py')
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='c4e2dc052ed164534e452db3b2f7a31483b38b657ed83ee34eed92f75f51dec1'
    u=types.ModuleType('published')
    u.__file__=str(path)
    # Retain the functions only. Omit platform-specific resource monitoring.
    text=raw.decode().split("if __name__ ==")[0]
    text=text[:text.index("import resource")]+text[text.index("from array import"):]
    exec(compile(text,str(path),'exec'),u.__dict__)
    u.progress=lambda *args: print(*args,flush=True)
    assert D==u.D and C==u.C
    return u

def curvature(u,records,reps,cat):
    # Each form indexed by the canonical SIX-graph, on its own pair order.
    # Pull the link back ONCE and evaluate using two partial sums.
    forms={}
    orders=list(permutations(range(6)))
    for j,z,k in records:
        assert type(j)==int and 0<=j<1<<20 and len(z)==6 and type(k)==int and k>0
        assert all(type(x)==int for x in z)
        i=cat[j]&1023
        assert i and reps[i][0]==j
        v=forms.setdefault(i,[0]*16)
        v[15]+=720*k*sum(z)**2
        aut=[p for p in orders if u.take(j,u.subbits(p))==j]
        assert len(aut)==len(reps[i][1]) and 720%len(aut)==0
        for p in aut:
            for t,(a,b) in enumerate(u.E):
                v[t]+=(1440//len(aut))*k*z[p[a]]*z[p[b]]
    print('Cuts',len(records),'types',len(forms),flush=True)
    return {i:(sums(v[:8]),sums(v[8:15]),v[15]) for i,v in forms.items()}

def sums(items):
    a=[0]
    for v in items:a+=[x+v for x in a]
    return a

def check(path):
    raw=path.read_bytes()
    print('Candidate SHA256',sha256(raw).hexdigest(),flush=True)
    pinned=sha256(raw).hexdigest()=='6b18a89092fb62d4bc04e47e5f02ab21ecc37aabe931a6cc9faa8947c55c0c4f'
    if path==Path('candidate.json') and not pinned: raise ValueError('Unrecognized certificate digest')
    cert=json.loads(raw)
    assert len(cert['shift'])==3 and all(type(x)==int for x in cert['shift']+list(cert['delta'].values()))
    scales=[(F+i)**2 for i in cert['shift']]
    u=published()
    small,left,_,w,plain,blocks,*_=u.coefficient_tables()
    weights=[[x+cert['delta'][str(x)] for x in r] for r in w]
    # Invariance under simultaneous relabelling follows from the upstream w test.
    signed=[(sum(w[i] for i in range(5) if b>>i&1),sum(w)) for b in range(32) for w in weights]
    cat,reps,pmaps=u.catalogue()
    cuts=curvature(u,cert['hessian'],reps,cat)
    plans=u.plans()
    deletions=u.deletions()
    num,den,peak=0,1,None
    no_cut=(0,1,None)
    mind=None
    prev=None
    for i,(b,h) in enumerate(u.representatives(cat,reps,pmaps)):
        if b!=prev:
            prev=b
            one,three,five=u.specialize(plans,b)
            ds=[(u.base(a,b),x,u.base(c,b),y) for (a,x),(c,y) in deletions]
            ds.append((b,[0]*32768,0,range(32768)))
        l1=sum(small[1][a|x[h]] for a,x in one)
        l3=sum(small[3][a|x[h]] for a,x in three)
        l5=wb=ws=0
        for a,x,c,y,r,l in five:
            vector,trans=left[a|x[h]]
            l5+=10*vector[trans[c|y[h]]]
            edge,weight=signed[r|l[h]]
            wb+=edge
            ws+=weight
        zl=zs=0
        for a,x,c,y in ds:
            index=cat[a|x[h]]
            record=cuts.get(index&1023)
            if record is None:continue
            lo,hi,total=record
            rawlink=c|y[h]
            p,q=pmaps[index>>10]
            t=p[rawlink&255]|q[rawlink>>8]
            zl+=lo[t&255]+hi[t>>8]
            zs+=total
        mask=b|(h<<20)
        n=T//35*mask.bit_count()+l1*scales[0]+l3*scales[1]+l5*scales[2]+WC*wb-HC*zl
        d=T+WC*ws-HC*zs
        assert d>0
        n0,d0=n+HC*zl,d+HC*zs
        assert d0>0
        if n0*no_cut[1]>no_cut[0]*d0:no_cut=n0,d0,mask
        if mind is None or d<mind:mind=d
        if n*den>num*d:
            num,den=n,d
            peak=(mask,l1,l3,l5,wb,ws,zl,zs)
            ties=1
        elif n*den==num*d:ties+=1
        if i%250000==0:print('Scored',i,flush=True)
    assert i+1==1295600
    print('Minimum denominator',mind)
    print('Peak (mask, Gram terms, signed sums, Hessian terms)',peak,'ties',ties)
    print('Raw',num,den)
    result=Fraction(num,den)
    print('Exact maximum',result)
    print('Same weights without curvature terms', Fraction(*no_cut[:2]), 'mask',no_cut[2])
    if pinned:
        assert result==Fraction(686282206202669043063694223482811147379,1231435606249638957500000000000000000000)
        assert result < Fraction(557302552175469,10**15) < Fraction(*no_cut[:2])
        assert ties==1 and peak[0]==17112825840
        assert mind==52948988023589397852000000000000000000000000
    assert result < Fraction(13712639322115603,24605275456776000)
    assert u.direct(peak[0],w,plain,blocks)[:3]==peak[1:4]
    print('PASS',flush=True)
if __name__=='__main__':check(Path(sys.argv[1] if len(sys.argv)>1 else 'candidate.json'))
