"""Standalone sharp multipliers and product identities. Run from repository root."""
import itertools,json
from pathlib import Path
from verify import require,unpack
from boxcheck import data

odd={'E'+str(i):3 for i in range(6)}
odd.update(X7=7, halfVP=3, Q8A=1, Q8=1, Q8p=3, Q8pp=3)
names={'halfVP':"(V7'+P7)/2",'Y7_real':'Y7','P7split':'P7'}
def vector(H,tag):
    return H[names.get(tag,tag.replace("p","'"))]

def letters(S):
    return ''.join(chr(65+i) for i in sorted(S))

def weighted(l):
    return {letters(S):a for S,a in l}

def check_local(v,k):
    n,L,R=unpack(v)
    require(n in (7,8),'party count')
    active=[S for S,a in L if 0 in S]
    for j in range(7):
        require(sum(a for S,a in L if j in S)==sum(b for S,b in R if j in S),'unbalanced terminal')
    require(not any(X<Z for X in active for Z,a in L),'active positive has a strict superset')
    M=frozenset(range(1,7))
    for D in ('BDF','BEG','CDG','CEF'):
        require(sum(w for S,w in L if 0 in S and letters(S&M)==D)==k,'star capacity')
    triangles=[set(x) for x in ('CEG','CDF','BEF','BDG')]
    matchings=[set(x) for x in ('BC','DE','FG')]
    total=0
    for S,a in R:
        if 0 not in S:continue
        if M<=S:total+=a
        else:require(any(set(letters(S&M))<=T for T in triangles+matchings),'nonuniversal label')
    require(total==k,'universal capacity')

def same_interval(H,tag):
    def active(v):
        return [[(S,a) for S,a in T if 0 in S] for T in unpack(v)[1:]]
    v=vector(H,tag)
    require(active(v)==active(H['F7']),'different A interval')
    check_local(v,2)

def identities(H):
    def combo(A):
        return [sum(k*a for k,a in zip((w for w,V in A),r)) for r in zip(*(V for w,V in A))]
    def mmi(T):
        left=[set(x+y) for x,y in itertools.combinations(T,2)]
        right=list(map(set,T))+[set(''.join(T))]
        return [left.count(set(S))-right.count(set(S)) for S in order]
    order=[''.join(S) for r in range(1,8) for S in itertools.combinations('ABCDEFG',r)]
    perm=str.maketrans('DEFG','FGDE')
    P=H['P7']
    W=[P[order.index(''.join(sorted(s.translate(perm))))] for s in order]
    base=[(1,H["V7'"]),(1,P)]
    for t,A in [('halfVP',[]),('X7',[W]),('E5',[mmi(['D','BG','CF']),mmi(['E','BF','CG'])])]:
        require(combo(base+[(2,x) for x in A])==[2*x for x in vector(H,t)],'product '+t)
        require(H["V7'"]!=vector(H,t),'trivial decomposition')
    check_local(H['F7'],2)
    for t in ['V7','V7p']:same_interval(H,t)
    for tag,k in odd.items():check_local(vector(H,tag),k)

def check(H,tag):
    k=2 if tag in odd else 1
    v=vector(H,tag)
    n,L,R=unpack(v,k)
    steps=[1 if tag=='P7split' and letters(X)=='BCFG' else a for X,a in L]
    groups=steps if tag!='Y7_real' else [0]*len(L)
    _,stats=data(v,f'certificates/{tag}.bits.gz',steps,groups,k)
    print(tag,k,stats,flush=True)
    return stats

def run():
    H=json.loads(Path('records/hip.json').read_text())
    identities(H)
    return {t:check(H,t) for t in [*odd,'V7','V7p','P7','P7split','Y7_real','Y7']}
if __name__=='__main__':run()
