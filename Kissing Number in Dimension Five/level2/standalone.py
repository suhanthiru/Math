"""Standard-library checks for the edge localizers and the archived dyadic table.

This program checks domains and edge inequalities. Run with --matrices to
also check exact matrices (Nyam-Osor for angular degrees through 18,
momentcrt for higher ones). This may take hours.
The faster enclosed-arithmetic matrix check is in exact.py.
"""
import argparse,sys,gzip,json,itertools,hashlib,subprocess,tarfile
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
from math import comb,prod
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
ZONALS='4f51a18c0d7f731861eb80443ba5e2d93a2cfb1d3692f173f4d2476111b7b824'
HASHES={'1420':'12937d1a9c4c15e01f002dc113ef9c61ad8066d0ad347fef489e4a8c6f40edef'}
HASHES['1422']='0726dc1e15c76a4d9ba35e7627708ec7b92b2351ec2f4f38136ee0c884aa074c'
HASHES['1424']='ef90c7aa33b2010fa2c13e71a84fb4b608032f1df895479cdf02cad8295ce10a'
HASHES['1822']='f2379dcd13fc2a41521171d4defef156dfcf0ed6dd7cda0da717a1ccec71eb41'
HASHES['1426']='ace1798d2fe594c89ebde32ad5faa654e2a73e53b5a8a851a9040bfa7f0349f5'
HASHES['2222']='f955c75207d2a7d54259086a81c37b39abe3c3347c16a89ebe1babfbec11611f'
HASHES['1428']='6599c75dc6a96388518cca2e1799d48aa1b07ed1f0fe8942a62cb7cebbf2bc3f'
HASHES['2424']='08bb3548f10d3609336287bc9cfac6911750e04ee33d4becc72e6c7e548629d6'
def require(p,what):
    if not p:raise ValueError(what)
def sha(b):return hashlib.sha256(b).hexdigest()
def determinant(G):
    if not G:return 1
    return sum((-1)**i*v*determinant([r[:i]+r[i+1:] for r in G[1:]]) for i,v in enumerate(G[0]) if v)
def load(name):
    raw=gzip.decompress((HERE/'certificates'/(name+'.json.gz')).read_bytes())
    require(sha(raw)==HASHES[name],'wrong table')
    W=json.loads(raw)
    expected=tuple(map(int,(name[:2],name[2:4])))
    require((W['d1'],W['d2'])==expected,'kernel degrees')
    require(type(W['Nnum']) is int and W['Nnum']>0,'singleton weight')
    return W,raw
def tally(W):
    counts=[0]*5
    num=defaultdict(int)
    D=1<<W['Q']
    for k,x,z in W['atoms']:
        require(k in (2,3,4) and type(z) is int and z>=0,'atom type')
        require(len(x)==comb(k,2) and all(type(t) is int and -D<=t and 2*t<=D for t in x),'angles')
        G=[[D]*k for _ in range(k)]
        edges=list(itertools.combinations(range(k),2))
        for (i,j),t in zip(edges,x):G[i][j]=G[j][i]=t
        counts[k]+=1
        for r in range(3,k+1):
            for s in itertools.combinations(range(k),r):
                require(determinant([[G[i][j] for j in s] for i in s])>=0,'Gram minor')
        # The signed coefficient of the square, via inclusion-exclusion
        # on sets rather than the pairwise product formula.
        for S in [tuple(range(k))]+(list(itertools.combinations(range(4),3)) if k==4 else []):
            factor=z if len(S)==k else -z
            r={i:sum(G[i][j] for j in S) for i in S}
            for i,j in itertools.combinations(S,2):
                num[G[i][j]]+=factor*(r[i]-r[j])**2
    print('domains passed. 1 singleton and',*counts[2:],'rows of sizes 2, 3, 4')
    return num,D,(1<<W['ZQ'])*D**2
def hscore(pack,kind):
    num,D,Z=pack
    # Weight h=(1-2t)f(t)^2, with f cubic in t.
    a=0
    for u,v in num.items():
        f=u*u*(3*D+4*u) if kind==0 else u*(2*D*D+8*D*u+7*u*u)
        a+=v*(D-2*u)*f**2
    return F(a,Z*D**7)
def bernstein(pack,d):
    # J_j=L((1+t)^j (1-2t)^(d-j)). Unnormalized Bernstein basis.
    num,D,Z=pack
    J=[0]*(d+1)
    for u,v in num.items():
        a,b=D+u,D-2*u
        p=v
        for i in range(d+1):
            J[i]+=p*b**(d-i)
            p*=a
    return [F(j,Z*D**d) for j in J]
def localizer_test(J):
    d=len(J)-1
    n=d//2+1
    # Products of the basis (1+t)^i (1-2t)^(r-i) for degrees r and
    # r (odd), or r and r-1 (even), with the appropriate prefactors.
    signs=[]
    for shift,size in [(0,n),(1,n-(1-d%2))]:
        A=[[J[i+j+shift] for j in range(size)] for i in range(size)]
        # Exact rational Schur complements, no floating point tests.
        for k in range(size):
            pivot=A[k][k]
            require(pivot>0,('localizer failed',d,shift,k))
            signs.append(pivot)
            for i in range(k+1,size):
                r=A[i][k]/pivot
                for j in range(k+1,size):A[i][j]-=r*A[k][j]
    return signs

def centroid(pack):
    """Mobius inversion of the squared total vector norm, times the edge sum."""
    D=1<<pack['Q']
    vals=defaultdict(int)
    for k,x,z in pack['atoms']:
        ed=list(itertools.combinations(range(k),2))
        for r in range(2,k+1):
            for I in itertools.combinations(range(k),r):
                E=[x[j] for j,(u,v) in enumerate(ed) if u in I and v in I]
                V=(-1)**(k-r)*z*(r*D+2*sum(E))
                for u in E:vals[u]+=V
    return vals,D,D*(1<<pack['ZQ'])

def energy_test(name,pack):
    source=centroid(pack)
    u=hscore(source,1)
    if name=='1420':require(F('-4.53014')<u<F('-4.53013'),'centroid energy')
    if name=='1422':require(F('-4.57343')<u<F('-4.57342'),'centroid energy')
    low=localizer_test(bernstein(source,6))
    print('PASS centroid test h1',float(u),'lowest degree-six pivot',float(min(low)))

def code(label,removed):
    c=json.loads((ROOT/'controls'/(label+'.json')).read_text())
    norm=c['norm2']
    rows=[r for j,r in enumerate(c['rows']) if j not in removed]
    require(norm==200 and len(c['rows'])==40 and len(rows)+len(removed)==40,'code size')
    require(all(len(r)==5 and all(type(v) is int for v in r) for r in rows),'five dimensions')
    def inner(u,v):return sum(x*y for x,y in zip(u,v))
    require(all(inner(r,r)==norm for r in rows),'sphere')
    total=list(map(sum,zip(*rows)))
    num=defaultdict(int)
    for u,v in itertools.combinations(rows,2):
        t=inner(u,v)
        require(2*t<=norm,'code angle')
        num[t]+=(inner(u,total)-inner(v,total))**2
    return len(rows),(num,norm,norm**2)

def mixture(pack,N,d,cases,lower):
    rest=1-sum(w for w,name,I in cases)
    require(rest>=0,'negative input proportion')
    B=[rest*j for j in bernstein(pack,d)]
    value=N*rest
    for w,name,I in cases:
        require(w>=0,'negative mixing')
        n,p=code(name,I)
        value+=w*n
        B=[b+w*j for b,j in zip(B,bernstein(p,d))]
    pivots=localizer_test(B)
    require(value>F(lower),'objective floor')
    print('all h up to degree',d, 'pivots',len(pivots),'positive. N =',value,'>',lower)

def matrices(name,raw):
    if int(name[:2])>18:
        subprocess.run([sys.executable,'-B','-u',str(HERE/'momentcrt.py'),name,'2'],check=True,cwd=ROOT)
        return
    scratch=HERE/'scratch'; scratch.mkdir(exist_ok=True)
    pol=scratch/'pol'; pol.mkdir(exist_ok=True)
    archive=ROOT/'universal'/'zonal_5.tgz'
    require(sha(archive.read_bytes())==ZONALS,'zonal data')
    with tarfile.open(archive) as z:
        for member in z:
            if member.isfile():
                fn=member.name.split('/')[-1]
                require(fn.startswith('pol-5-2-') and '\\' not in fn and fn.endswith('.txt'),'zonal file name')
                data=z.extractfile(member).read()
                if not (pol/fn).exists() or (pol/fn).read_bytes()!=data:(pol/fn).write_bytes(data)
    fname=scratch/(name+'-verified.json')
    fname.write_bytes(raw)
    script=HERE/'data'/'lb2_check.py'
    require(sha(script.read_bytes())=='08ab0a76362b5a0b44d9fa8b15b8290b3b616a551fa58f7b7c23d8111c7f9304','published checker hash')
    subprocess.run([sys.executable,'-I','-B','-u',str(script),str(fname),str(pol)],check=True,cwd=ROOT)
def check(name,check_matrices):
    W,raw=load(name)
    N=F(W['Nnum'],1<<W['ZQ'])
    print(name,sha(raw),'objective',N)
    pack=tally(W)
    a,b=hscore(pack,0),hscore(pack,1)
    print('h0',float(a),'h1',float(b))
    if name in ('1420','1422'):energy_test(name,W)
    if name=='1420':
        require(N>F('43.36782649'),'N')
        require(F('.38413')<a<F('.38414') and F('-.48495')<b<F('-.48494'),'score')
        localizer_test(bernstein(pack,6))
        mixture(pack,N,7,[(F(1,500),'D5',(8,10,12,14,20,36))],'43.349')
        mixture(pack,N,9,[(F(6358553,10**9),'Q5',(0,3,6,9,12)),(F(33207691,10**9),'Q5',(0,3,6,9,12,15))],'43.0035')
    if name=='1422':
        require(N==F(6060968400220743,140737488355328) and N>F('43.06577'),'N')
        require(F('1.05704')<a<F('1.05705') and F('.03219')<b<F('.03220'),'score')
        signs=localizer_test(bernstein(pack,7))
        print('PASS all degree-nine weights, smallest homogeneous-basis pivot',float(min(signs)))
    if name=='1424':
        require(N==F(3032661614609607,70368744177664) and N>F('43.09671'),'N')
        require(F('.86111')<a<F('.86112') and F('.77716')<b<F('.77717'),'score')
        for d in (7,8):
            signs=localizer_test(bernstein(pack,d))
            print('PASS multiplier degree',d,'smallest homogeneous-basis pivot',float(min(signs)))
        E=centroid(W)
        cs=hscore(E,1)
        require(F('-2.05507')<cs<F('-2.05506'),'centroid h1')
        localizer_test(bernstein(E,6))
        print('centroid h1',float(cs))
        mixture(pack,N,9,[(F(185623,250000000),'D5',(0,1,4,5,8)),
                          (F(868197,500000000),'Q5',(0,3,6,9))],'43.07837')
        mixture(pack,N,10,[(F(885289,100000000),'Q5',(0,3,6,9,12,15))],'43.01618')
    if name=='1426':
        require(N==F(6060323882994575,140737488355328) and N>F('43.06119'),'N')
        require(F('.57261')<a<F('.57262') and F('.32526')<b<F('.32527'),'score')
        for d in (7,8):
            signs=localizer_test(bernstein(pack,d))
            print('PASS multiplier degree',d,'smallest homogeneous-basis pivot',float(min(signs)))
    if name=='1428':
        require(N==F(1516424855283291,35184372088832) and N>F('43.0993866099'),'N')
        require(F('.53656')<a<F('.53657') and F('.17460')<b<F('.17461'),'score')
        signs=localizer_test(bernstein(pack,7))
        print('PASS 1428 degree-nine family. Smallest pivot',float(min(signs)))
        mixture(pack,N,8,[(F(2479323,10**9),'Q5',(0,3,6,9,12,15))],'43.07682629')
    if name=='2424':
        require(N==F(6081336563957547,140737488355328) and N>F('43.2104951923'),'N')
        require(F('.63989')<a<F('.63990'),'score')
        for d in (7,8):
            signs=localizer_test(bernstein(pack,d))
            print('PASS multiplier degree',d,'smallest homogeneous-basis pivot',float(min(signs)))
        mixture(pack,N,9,[(F(95129,10**9),'D5',(8,10,12,14,20,36))],'43.209619')
        mixture(pack,N,10,[(F(116367,10**9),'D5',(8,10,12,14,20,36))],'43.20942339')
    if name=='1822':
        require(N==F(760520942251021,17592186044416) and N>F('43.23061'),'N')
        require(F('.29829')<a<F('.29830'),'score')
        for d in (7,):
            signs=localizer_test(bernstein(pack,d))
            print('PASS multiplier degree',d,'smallest homogeneous-basis pivot',float(min(signs)))
    if name=='2222':
        require(N==F(759702711325515,17592186044416) and N>F('43.18409'),'N')
        require(F('.53463')<a<F('.53464') and F('.93224')<b<F('.93225'),'score')
        for d in (7,):
            signs=localizer_test(bernstein(pack,d))
            print('PASS multiplier degree',d,'smallest homogeneous-basis pivot',float(min(signs)))
        mixture(pack,N,10,[(F(48493,50000000),'D5',(0,1,4,5,8)),
                           (F(58463,250000000),'D5',(0,1,4,5,8,9))],'43.174014')
    if check_matrices:matrices(name,raw)
    else:print('Separate matrix check required. Use --matrices or exact.py.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('name',choices=HASHES,nargs='?',default='1420')
    ap.add_argument('--matrices',action='store_true')
    opt=ap.parse_args()
    check(opt.name,opt.matrices)
