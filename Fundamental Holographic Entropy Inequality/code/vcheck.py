"""Check the two extra graphs by flows and by direct minimization over bulk spins."""
from rank import require,subsets,flowcut,check,basis,checked
from verify import unpack
from boxcheck import data,double_check
from hipcheck import vector,same_interval
from itertools import combinations
import json,math
from pathlib import Path

def enumerate_states(g,n):
    m,E=checked(g,n)
    b=m-n-1
    require(0<=b<=18,'brute force size')
    de=[0]*(1<<b)
    # Bulk-bulk contribution is independent of the terminal word.
    for i,j,w in E:
        if min(i,j)>n:
            for a in range(1<<b):
                if (a>>(i-n-1)^a>>(j-n-1))&1:de[a]+=w
    scores=[]
    for key in subsets(n):
        z=0
        delta=[0]*b
        for i,j,w in E:
            if i>j:i,j=j,i
            if i>n:continue
            if j<=n:
                z+=w*((key>>i^key>>j)&1)
            elif (key>>i)&1:
                z+=w
                delta[j-n-1]-=w
            else:delta[j-n-1]+=w
        vals=[z]
        for w in delta:vals.extend([x+w for x in vals])
        scores.append(min(x+y for x,y in zip(vals,de,strict=True)))
    return scores

def check_rank(H,t):
    v=vector(H,t)
    same_interval(H,t)
    graphs=json.loads(Path(f'certificates/{t}_tight.json').read_text())
    original=graphs['graphs']
    require(graphs['parties']==7 and len(original)==125,'old graph count')
    extra=json.loads(Path(f'certificates/{t}_extra.json').read_text())
    R=check(original+[extra],7,v)
    require(R[-1]==enumerate_states(extra,7),'brute force for new graph')
    f=[sum(a*b for a,b in zip(s,H['F7'])) for s in R]
    if t=='V7':require(not any(f[:-1]) and f[-1]>0,'V7 F7 values')
    multipliers=[]
    for p in (1000003,1000033):
        keep,cols=basis(R,p)
        require(len(keep)==126,'rank')
        multipliers.append(next(i for i in range(127) if i not in cols))
    stats=dict(vertices=extra['vertices'],edges=len(extra['edges']),F7=f[-1],omit=multipliers)
    print(t,'tight rank 126',stats,flush=True)
    return R,stats

def run():
    H=json.loads(Path('records/hip.json').read_text())
    out={}
    for tag in ('V7','V7p'):
        v=vector(H,tag)
        _,stats=check_rank(H,tag)
        n,L,R=unpack(v)
        s=[math.gcd(a,2) for _,a in L]
        T,x=data(v,f'certificates/{tag}half.bits.gz',s,[0]*len(s))
        d=double_check(v,T)
        out[tag]=dict(graph=stats,fixed=sum(a for S,a in L),intermediate=x,doubled=d)
        print(tag,'doubling',x,d,flush=True)
    return out

if __name__=='__main__':run()
