"""Independent finite proof checker for five-vertex oriented flag inequalities.
Uses Python integers. No SDP software, numerical libraries or solver files needed.
"""
import sys,json,hashlib
from fractions import Fraction as R
from pathlib import Path
from itertools import combinations,permutations,product
from math import lcm
if not __debug__:raise RuntimeError('Assertions required')
V=range(5)
P=list(permutations(V))
trip=list(combinations(V,3))
E={p:1<<i for i,t in enumerate(trip) for p in permutations(t)}
squares=[sum(E[t] for t in combinations(h,3)) for h in combinations(V,4)]
def digest(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def orbit():
    seen=set()
    for code in range(3**10):
        if code in seen:continue
        g=code
        M=[[0]*5 for i in V]
        for i in V:
            for j in range(i):
                g,z=divmod(g,3)
                M[j][i]=z;M[i][j]=(3-z)%3
        flags=[]
        for a,b,c,d,e in P:
            j=M[a][b]+3*M[a][c]+9*M[b][c]
            x=M[a][d]+3*M[b][d]+9*M[c][d]
            y=M[a][e]+3*M[b][e]+9*M[c][e]
            other=j+27*x+729*(y+27*M[d][e])
            assert other>=code
            seen.add(other)
            canon=lambda i,l:min(M[a][i]+3*M[a][l]+9*M[i][l],M[a][l]+3*M[a][i]+9*M[l][i])
            flags.append((j,x,y,canon(b,c),canon(d,e),E[a,d,e]))
        allow=path=0
        for i,j,k in trip:
            u=(i,j,k)
            ds=[(M[a][b],M[a][c]) for a,b,c in [u,(j,k,i),(k,i,j)]]
            if (0,0) in ds or (1,1) in ds:continue
            allow|=E[u]
            if any(0 in r for r in ds) and any(set(r)=={1,2} for r in ds):path|=E[u]
        yield code,flags,allow,path
    assert len(seen)==59049
def check(file):
    data=json.loads(file.read_bytes())
    print('Certificate',file.name,digest(file),flush=True)
    assert data['mode'] in ('all','free')
    U=data['weight_scale'];S=data['factor_scale']
    assert type(U)==type(S)==int and min(U,S)>0
    B={}
    for k,j,F,R0 in data['blocks']:
        assert k in (1,3) and all(type(t) is int for t in [k,j,*F])
        assert (k,j) not in B and len(set(F))==len(F)==len(R0)
        assert len(set(map(len,R0)))==1 and all(type(v) is int for r in R0 for v in r)
        B[k,j]={(a,b):sum(w*v for w,v in zip(x,y)) for a,x in zip(F,R0) for b,y in zip(F,R0)}
    W=data['weights']
    assert all(type(k) is int and k>=0 for pair in W.values() for k in pair)
    kind=data['objective']
    if data['mode']=='all':
        wmax={'r':90,'x0,0,1':4,'x0.5,21,22':80}[kind]
        assert all(0<p-q<=wmax*U for p,q in W.values())
    assert kind=='r' or kind.startswith('x')
    if kind=='r':s,t,w,c=R(1),R(0),R(0),R(0)
    else:
        s,t,w=map(R,kind[1:].split(','))
        c=-s/3
    T=lcm(S*S,9*U,10**6*U,s.denominator,9*t.denominator,w.denominator,c.denominator)
    def lift(x):
        v=T*x;assert v.denominator==1
        return v.numerator
    raw={}
    for j in range(27):
        ab,ac,bc=j%3,j//3%3,j//9
        raw[j]=lift(c+s*(ab==0)+t*((ab==1 and ac==1)-R(int(bool(ab)),3)+R(1,9))+w*(ab==ac==0 and bc!=0))
    best=best_upper=None
    n=basic=0
    minavg=None
    for h,flags,allow,optional in orbit():
        basic+=1
        needs=[r for r in squares if allow&r==r]
        if needs and data['mode']=='free':continue
        coeff={E[u]:0 for u in trip}
        grad=correction=score=0
        for j,x,y,a,b,k in flags:
            g=B[1,0][a,b]+(B[3,j][x,y] if (3,j) in B else 0)
            score+=raw[j]+(T//(S*S))*g
            u,v=W[str(a)]
            grad+=u-v
            correction+=v
            coeff[k]+=u-v
        if minavg is None or grad<minavg:minavg=grad
        score-=5*(T//(9*U))*grad
        cost=optional if data['mode']=='all' else 0
        while True:
            if all(mask&cost for mask in needs):
                edge=allow^cost
                val=score+(T//U)*sum(c0 for k,c0 in coeff.items() if k&edge)
                strong=9*val+(T//(10**6*U))*correction*(9*557277-5*10**6)
                if best is None or val>best[0]:best=(val,h,edge)
                if best_upper is None or strong>best_upper[0]:best_upper=(strong,h,edge)
                n+=1
            if cost==0:break
            cost=(cost-1)&optional
    assert basic==582 and n=={'all':4078,'free':559}[data['mode']]
    print('orientations',basic,'accepted hosts',n,'objective',kind,'least average multiplier',R(minavg,120*U))
    if minavg>=0:
        print('pure sign certificate',R(best[0],120*T),'peak',best[1:])
    bnd=R(best_upper[0],9*120*T)
    print('with upper bound 557277/1000000:',bnd,'peak',best_upper[1:],'ceiling billionths',-(-bnd.numerator*10**9//bnd.denominator),flush=True)
    assert minavg>=0, 'need the external density bound or a different certificate'
    return R(best[0],120*T)
if __name__=='__main__':
    for name in sys.argv[1:]:check(Path(name))
