"""Lift centered star examples by subtracting their pair mutual informations."""
from stars import *
from encode import solve
from verify import verify
import gzip
from lift import fmt
from labels import size
def centered(v):
    vt=null(v)
    g=math.gcd(*vt)
    return [e//g for e in vt]
def sb(q):
    n=len(q).bit_length()
    a=M(n)
    b=-(a.T@np.diag(q)@a)
    assert not b[0].any()
    v=list(q)
    for i,j in it.combinations(range(n),2):
        if b[i,j]:
            v[masks(n).index(2**i+2**j)]+=b[i,j];v[i]-=b[i,j];v[j]-=b[i,j]
    return list(map(int,v))

def ssacone(v):
    """Elementary SSA decomposition on the A interval with A implicit"""
    from scipy.optimize import linprog
    n=len(v).bit_length()
    D=[]
    for j,k in it.combinations(range(n-1),2):
        for m in range(1<<(n-1)):
            b=1<<j;c=1<<k
            if m&(b+c):continue
            y=np.zeros(1<<(n-1));y[m+b]=y[m+c]=1;y[m]=y[m+b+c]=-1
            D.append(y)
    r=dict(zip(masks(n),v))
    t=np.array([r[2*m+1] for m in range(1<<(n-1))])
    res=linprog(np.ones(len(D)),A_eq=np.array(D).T,b_eq=t)
    return res.success
def candidate(tag):
    q=centered(hipvec(tag))
    v=sb(q)
    n,L,R=terms(v)
    print(tag,'lhs',size(L,False),'rhs',size(R),'SSA',ssacone(q),flush=True)
    path=Path('tmp/comp'+tag.replace("'","p")+'.json.gz')
    stat,cert=solve(v,k=2,mode='real',timeout=40,table_path=path,backend='g4')
    print('scale two',stat,verify(cert) if cert else '',flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:candidate(name)
