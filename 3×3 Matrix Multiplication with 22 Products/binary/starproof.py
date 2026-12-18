"""Recheck 8 occurrences with a repetition in a 4-space of type 327, 331, 345.
The two-stage proof uses the through-center and missing-center plane results.
"""
from pathlib import Path
from collections import Counter
import os,tempfile,subprocess,json,argparse,ast,hashlib,re,struct
from geo import *
from upper import pair,verify,target
from crosslift import Probe,splits,collisions,residual,aff
from tangent import restorations
D=Path(__file__).resolve().parent
P=D/'proofs'/'stars.json'
IDS=[327,331,345]
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def lines(p):return p.read_text(encoding='utf-8-sig').splitlines()
def check_profiles(d,i,H):
    # Profile file records a row only for a successful or deferred case.
    q,=[l for l in lines(d/'flat15.log')if l.startswith(str(i)+' nodes ')]
    a=q.split()
    assert a[3:8]==['raw','1','canonical','1','digest']
    assert a[9:17]==['stop','false','search','16','solved','1','left','0']
    row,=lines(d/f'four{i}.profiles')
    v=list(map(int,row.split()))
    assert v[:3]==[1,1,16] and len(v)==18
    a=Counter(v[3:]);assert sorted(a.values())==[3]*5
    assert len(basis(a))==5 and len(basis(H))==5 and len(H)==5
    assert sorted(sum(dot(x,h)<<j for j,h in enumerate(H))for x in a)==[1,2,4,8,16]
    return v
def checked_stars(d,i,h,u):
    # Rebuild every root from a tensor contraction in B-major order,
    # with a direct matrix rank and simultaneous conjugation check.
    line,=[l for l in lines(d/'triples.log')if l.startswith(str(i)+' ')]
    _,n,t,tail=line.split(' ',3)
    assert (int(n),int(t))==(3919744,58**5)
    hb,ub,stats=ast.literal_eval('('+tail.replace('] [','], [')+')')
    assert hb==h and set(span(ub))==set(span(u))
    b=span([next(f for f in range(1,512)if all(dot(f,w)==(j==k)for k,w in enumerate(ub)))for j in range(4)])
    def block(h,z):
        return sum(1<<(9*(3*(i%3)+k%3)+3*(k//3)+i//3)for i in bits(h)for k in bits(z))
    pr=[p for p in range(512)if mul(p,p)==p];assert len(pr)==58
    tab=[{p:block(x,p)for p in pr}for x in h]
    conj=[{p:mul(mul(x,p),inv[x])for p in pr}for x in GL]
    # Independent count of the number of orbits of idempotent quintuples.
    assert sum(sum(x[p]==p for p in pr)**5 for x in conj)==168*int(n)
    counts=[[0]*4 for _ in range(16)];seen=set()
    for x in struct.iter_unpack('<6H',(d/f'tr{i}.sta').read_bytes()):
        assert x not in seen;seen.add(x)
        j=x[0];assert 1<=j<=15
        images={tuple(f[p]for p in x[1:])for f in conj}
        assert x[1:]==min(images)
        z=target(b[j])
        for l,p in enumerate(x[1:]):z^=tab[l][p]
        r=len(basis(z>>(9*t)&511 for t in range(9)))
        assert r in (2,3)
        counts[j][r-2]+=1;counts[j][r]+=len(images)
    assert counts==stats
    return dict(tuples=int(n),ranks=counts,record=sha(d/f'tr{i}.sta'))
def check_quotient_file(d,i,u):
    count=cnt=0;points=Counter();U=set(span(u))
    for t in struct.iter_unpack('<64H',(d/f'tr{i}.points').read_bytes()):
        a=t[0];s=list(zip(t[1::3],t[2::3],t[3::3]));points[a]+=1;count+=1
        assert a in U and sum(f in U for f,g,h in s)==6
        assert len(verify(s,[a]))==21 and not any(restorations(s,a))
        ps=[pair(b,c)for x,b,c in s]
        assert len(basis(ps))==21
        p=Probe(ps)
        for mask,m in p.fiber(aff(s,a&-a)).items():
            q=[(x^((mask>>l&1)*a),b,c)for l,(x,b,c)in enumerate(s)]
            for w,z in splits(m):
                r=[(x,b,tr(c))for x,b,c in q+[(a,*w),(a,*z)]]
                assert not residual(r)and not list(collisions(r))
                cnt+=1
    return count,cnt,dict(points)
def check(d,i):
    _,lb,u=list(tab())[i];assert lb==15 and len(u)==4
    h=sorted(x for x in span(perp(u))if rank(x)==1)
    t=check_profiles(d,i,h)
    r=checked_stars(d,i,h,u)
    work=lines(d/f'tr{i}.work');assert len(work)==105
    pairs=[(a,m)for a in range(1,16)for m in range(1,16)if m<(m^a)]
    last=Counter()
    for k,l in enumerate(work):
        a,m,*v=map(int,l.split()[:6])
        assert (a,m)==pairs[k]and sorted(v)==[b for b in range(16)if dot(a,b)==0 and dot(m,b)]
        assert all(r['ranks'][j][2]==0 for j in v[:2])or any(not sum(r['ranks'][j])for j in v)
        z={k:int(n)for k,n in re.findall(r'(\w+): (\d+)',l)}
        assert z['stars']==k+1 and z['matches']>=z['commute'] and z['valid']>=z['almost']
        assert z['almost']<=z['complete']<=3*z['almost'] and z['tests']==21*z['complete']
        assert z['hit']==0 and z['full']==3*z['pairs']
        assert all(z[k]>=last[k]for k in z if k!='hash')
        last=Counter(z)
    n,lifts,pts=check_quotient_file(d,i,u)
    assert (n,lifts)==(last['complete'],last['full'])
    r.update(profile=t,counts=dict(last),blocks=sha(d/f'tr{i}.work'),points=pts,point_hash=sha(d/f'tr{i}.points'))
    print(i,dict(last),pts,flush=True)
    return r
def main():
    if not __debug__:raise RuntimeError('enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    m=p.add_mutually_exclusive_group();m.add_argument('--replay',action='store_true');m.add_argument('--collect',action='store_true')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='starproof_',dir=D)as tmp:
        d=Path(tmp)if a.replay else D
        if a.replay:
            for k in ('flat15','triples','stars'):
                exe=d/(k+('.exe'if os.name=='nt'else''))
                subprocess.run(['rustc','-Awarnings','--edition=2021','-C','target-cpu=native','-O',str(D/(k+'.rs')),'-o',str(exe)],check=True,cwd=d)
                out=subprocess.check_output([str(exe),*(['200000','3000']if k=='flat15'else[]),*map(str,IDS)],cwd=d,text=True)
                assert 'HIT'not in out
                (d/(k+'.log')).write_text(out,encoding='ascii')
        r={i:check(d,i)for i in IDS}
        if a.collect:P.write_text(json.dumps(r,indent=1)+'\n',encoding='ascii')
        assert json.loads(json.dumps(r))==json.loads(P.read_text())
    print('Star proof verified')
if __name__=='__main__':main()
