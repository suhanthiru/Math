"""Eight distinct points, exterior W centre, five triple groups.
All root tables are rebuilt by jordan.rs with --replay. Requires stars.json.
"""
from geo import *
from upper import target
from itertools import combinations
from tempfile import TemporaryDirectory
import hashlib,os,subprocess,json,argparse,struct
ROOT=Path(__file__).resolve().parent
IDS=[327,331,345]
IDX=range(1,16)
proof=ROOT/'proofs'/'jordan.json'
def fixed(b):return (b&1)*273^(b>>1&1)*256^(b>>2)*2
def block(h,p):
    return sum(1<<(9*(3*(i%3)+k%3)+3*(k//3)+i//3)for i in bits(h)for k in bits(p))
def mrank(m):
    return len(basis(m>>(9*t)&511 for t in range(9)))
def geom(i):
    _,lb,u=list(tab())[i];assert lb==15 and len(u)==4
    h=sorted(x for x in span(perp(u))if rank(x)==1)
    assert len(h)==5 and len(basis(h))==5
    f=span([next(a for a in range(1,512)if all(dot(a,w)==(j==k)for k,w in enumerate(u)))for j in range(4)])
    t=[target(x)for x in f]
    assert t==[block(x,273)for x in f]
    return h,span(u),f,t,[[block(x,p)for p in range(512)]for x in h]
ops=[tuple(mul(mul(g,p),inv[g])for p in range(512))for g in GL]
trans={(b,p):[op for op in ops if op[p]==fixed(b)]for b in range(8)for p in range(512)}
def read(path,i,j,z,ref):
    h,U,f,t,v=z
    raw=(path/f'jo{i}_{j}.bin').read_bytes()
    bank=defaultdict(dict);mins=[[4]*8 for _ in range(16)]
    idem=[[0]*2 for r in range(16)]
    count=0;seen=set()
    for row in struct.iter_unpack('<8H',raw):
        r,b,k,*p=row;count+=1
        assert r in IDX and k in (2,3) and row not in seen
        seen.add(row)
        assert all(a==j or mul(y,y)==y for a,y in enumerate(p))
        m=t[r]
        for a,y in enumerate(p):m^=v[a][y]
        assert mrank(m)==k
        if b<4:
            stab=sum(all(op[y]==y for y in p)for op in ops)
            idem[r][k-2]+=168//stab
        mins[r][b]=min(mins[r][b],k)
        assert trans[b,p[j]]
        for op in trans[b,p[j]]:
            q=tuple(op[y] for y in p)
            if q in bank[r,b,k]:continue
            w=t[r]
            for a,y in enumerate(q):w^=v[a][y]
            assert mrank(w)==k and q[j]==fixed(b)
            bank[r,b,k][q]=w
    assert idem==[x[2:]for x in ref[str(i)]['ranks']]
    return dict(sha=hashlib.sha256(raw).hexdigest(),records=count,mins=mins),bank
active=[sum(1<<s for s in IDX if dot(s,r))for r in range(16)]
mask=[[sum(1<<(16*u+a)for u in IDX for a in range(16)if dot(a,r)+2*dot(u,r)==k)for k in range(4)]for r in range(16)]
def placements():
    out=[]
    for S in combinations(IDX,8):
        m=sum(1<<s for s in S)
        h=[(m&p).bit_count()for p in active]
        if min(h[1:])<3:continue
        forbid=0
        for u in S:
            if any((u^s)in S for s in S):forbid|=65535<<(16*u)
        for x in S:
            low=sorted((h[r]-dot(r,x),dot(r,x),r)for r in IDX if h[r]-dot(r,x)<4)
            out.append((m,x,low,forbid))
    assert len(out)==27000
    return out
@lru_cache(None)
def commute(p,q):
    return mul(p,q)==mul(q,p)
# Masks in five group algebras must commute within each group.
def compat(a,b):
    return all(commute(x,y)for x,y in zip(a,b))
def checkone(z,j,x,u,a,S,low,bank,stats):
    h,U,f,t,v=z
    S^=1<<x
    n=[(p&S).bit_count()for p in active]
    cand={}
    for size,e,r in low:
        b=dot(r,a)+2*dot(r,u)+4*e
        assert size==n[r]
        if size==3 and bank[r,b,2]:continue
        vals=bank[r,b,size]
        assert vals
        cand[r]=vals
    L=[]
    for r in sorted(cand,key=lambda r:(len(cand[r]),r)):
        if r not in span(L):L.append(r)
    assert len(L)==4
    w=1
    for r in L:w*=len(cand[r])
    stats['box']+=w
    def rec(B,R):
        d=len(R)
        if d==4:raise AssertionError(('Compatible quadruple',j,x,u,a,S,L,R))
        r=L[d]
        for p,m in cand[r].items():
            if not all(compat(p,q)for q in R):continue
            stats['steps']+=1
            c={k^r:z^m for k,z in B.items()}
            if any(mrank(q)>n[h]for h,q in c.items()if h!=r):continue
            rec({**B,**c},R+[p])
    rec({0:0},[])
def solve(path,i,j,z,plans,ref):
    val,banks=read(path,i,j,z,ref);mins=val['mins']
    good={(e,b,r):sum(mask[r][q]for q in range(4)if mins[r][q+4*b]<=e)for r in IDX for e in (2,3)for b in (0,1)}
    stats=Counter()
    for S,x,low,forbid in plans:
        m=-1
        for w in low:
            m&=good[w]
            if not m:break
        if not m:continue
        stats['rankcases']+=m.bit_count();m&=~forbid
        if not m:continue
        stats['placements']+=1;stats['flags']+=m.bit_count()
        for p in bits(m):
            checkone(z,j,x,p>>4,p&15,S,low,banks,stats)
    val['stats']=dict(stats);print(i,j,dict(stats),flush=True)
    return val
def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    m=p.add_mutually_exclusive_group();m.add_argument('--replay',action='store_true');m.add_argument('--collect',action='store_true')
    a=p.parse_args()
    ref=json.loads((ROOT/'proofs'/'stars.json').read_text())
    plans=placements()
    with TemporaryDirectory(dir=ROOT,prefix='jordan_')as td:
        path=Path(td)if a.replay else ROOT
        if a.replay:
            exe=path/('jordan.exe'if os.name=='nt'else'jordan')
            subprocess.run(['rustc','-Awarnings','--edition=2021','-C','target-cpu=native','-O',str(ROOT/'jordan.rs'),'-o',str(exe)],check=True,cwd=path)
            subprocess.run([str(exe),*map(str,IDS)],check=True,cwd=path,stdout=subprocess.DEVNULL)
        result={}
        for i in IDS:
            z=geom(i)
            result[str(i)]=[solve(path,i,j,z,plans,ref)for j in range(5)]
        if a.collect:proof.write_text(json.dumps(result,indent=1)+'\n',encoding='ascii')
        assert result==json.loads(proof.read_text())
        print('Jordan check passed')
if __name__=='__main__':main()
