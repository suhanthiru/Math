"""Full check and replay of the grouped quotient and lifts in type 428.

Also optionally compare orbit sets for 414 and 416 to their unrestricted
factor lists. All coordinate conventions are as in planes.md.
"""
from pathlib import Path
import argparse,struct,hashlib,subprocess,tempfile,json,os
from collections import Counter
from functools import lru_cache
from geo import GL,inv,mul,basis,span
from upper import pair,verify
ROOT=Path(__file__).resolve().parent
GEN=[243918,906,139,'41b280b018bd570a',117285,77,33]
SOL=[2133504,33096,27972,33096,33096,0]
CODE='cb9c1195f2dd6307'
NAMES='lists systems solved trials admissible roots surviving balanced mixed internal external refined linear consistent refined_hits seconds'.split()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def words(f):return f.read_text(encoding='utf-8-sig').splitlines()
def digest(f):return hashlib.sha256(''.join(x+'\n'for x in words(f)).encode('ascii')).hexdigest()
def read(f):
    for x in struct.iter_unpack('<51H',f.read_bytes()):
        assert min(x)>0 and max(x)<512
        s=list(zip(x[::3],x[1::3],x[2::3]))
        assert sorted(y[0]for y in s)==list(x[::3])
        yield s
@lru_cache(None)
def table():
    assert len(GL)==168
    return [(tuple(mul(x,g)for x in range(512)),tuple(mul(inv[g],x)for x in range(512)))for g in GL]
@lru_cache(300000)
def product(x,y):return pair(x,y)
def key(s,l=range(512),r=range(512)):
    z={}
    for a,b,c in s:z[a]=z.get(a,0)^product(l[b],r[c])
    return tuple(z.items())
def orbits(d,i,stem):
    n={414:43,416:282,428:197}[i]
    raw={key(s)for s in read(d/(stem+'.bin'))}
    num=0
    prev=set()
    sz=Counter()
    for s in read(d/f'min{i}.bin'):
        k=key(s)
        assert k in raw and k not in prev
        orbit={key(s,l,r)for l,r in table()}
        assert k in orbit and not(prev&orbit)
        prev.update(orbit);sz[len(orbit)]+=1
        num+=1
        if i==428:
            assert len(verify(s,span([1,16,96])))==17
            for a,_ in k:
                t=[(b,c)for j,b,c in s if j==a]
                assert 1<=len(t)<=3 and len(basis(b for b,c in t))==len(t)==len(basis(c for b,c in t))
    assert num==n and raw<=prev
    if i==428:assert len(prev)==len(raw)==33096 and sz=={168:197}
    print('Orbit check',i,len(raw),num,sz,flush=True)
    return [len(raw),num,len(prev)]
def check(d):
    rows=words(d/'flat428.profiles')
    tr=words(d/'grp428all.transcript')
    assert len(tr)==len(rows)==GEN[5]+GEN[6]
    last=hit=0;count=[0]*6
    for v,w in zip(rows,tr):
        i,y,n,*p=map(int,v.split())
        assert last<i<=GEN[2]and y in (0,1)and len(p)==17
        last=i;hit+=y
        assert 1<=n<=3001 and (y or n==3001)
        a=w.split()
        assert len(a)==8 and int(a[0])==i
        z=list(map(int,a[1:-1]));assert z[-1]==0 and z[0]<=3500000
        assert z[1]>=z[3]==z[4] and (z[3]>0 or not y)
        count=[u+v for u,v in zip(count,z)]
    assert count==SOL and hit==GEN[5] and tr[-1].split()[-1]==CODE
    assert (d/'grp428all.bin').stat().st_size==102*SOL[3]
    orbs=orbits(d,428,'grp428all')
    work=words(d/'min428.work')
    assert len(work)==4
    total=Counter()
    for k,w in enumerate(work):
        row=w.split();assert len(row)==19 and len(row[-1])==16
        t={key:int(x)for key,x in zip(NAMES,row[2:-1])}
        lo,hi=map(int,row[:2])
        assert lo==64*k and hi==min(lo+64,197)
        assert t['lists']==hi-lo and t['surviving']<=t['lists']
        assert t['balanced']==0 and t['seconds']==t['mixed']
        assert t['internal']==12*t['mixed'] and t['external']>=17*t['internal']//4
        assert t['linear']==t['internal']+t['external']+t['refined']
        assert t['consistent']==t['refined']==t['refined_hits']==0
        assert t['systems']>=t['solved'] and t['trials']>=t['admissible']
        total.update(t)
    assert total['lists']==197
    print('Lift totals',dict(total),flush=True)
    return dict(id=428,profiles=GEN,completions=SOL,hash=CODE,orbits=orbs,
                counts=dict(total),text={n:digest(d/n)for n in ['flat428.profiles','grp428all.transcript','min428.work']},
                data={n:sha(d/n)for n in ['grp428all.bin','min428.bin']})
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser()
    m=p.add_mutually_exclusive_group()
    m.add_argument('--replay',action='store_true')
    m.add_argument('--collect',action='store_true')
    p.add_argument('--cross',action='store_true',help='also compare smaller examples in place')
    a=p.parse_args()
    if a.cross:
        for i in [414,416]:
            orbits(ROOT,i,'full'+str(i));orbits(ROOT,i,'grp'+str(i))
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='groupproof_')as tmp:
        d=Path(tmp)if a.replay else ROOT
        def run(name,*args):
            exe=d/(name+('.exe' if os.name=='nt'else''))
            subprocess.run(['rustc','--edition','2021','-O','-Awarnings','-C','target-cpu=native',
                            str(ROOT/(name+'.rs')),'-o',str(exe)],cwd=d,check=True)
            print('Running',name,*args,flush=True)
            out=subprocess.check_output([str(exe),*map(str,args)],cwd=d,text=True)
            assert 'HIT'not in out
            line=out.strip().splitlines()[-1]
            print(line,flush=True)
            return line
        if a.replay:
            v=run('flat17',100000,3000,428)
            assert v.startswith('428 nodes {} raw {} canonical {} digest {} stop false search {} solved {} left {} '.format(*GEN))
            v=run('groupflat',428,10000,3500000,'grp428all')
            assert v==f'428 {SOL} {CODE}'
            assert run('grpmin','grp428all','min428.bin')=='grp428all terms 33096 groups 33096 normalized 197'
            run('grpfull',428,'min428.bin',0,1000000,3,'min428.work',64)
        record=check(d)
        f=ROOT/'proofs'/'flat428.json'
        if a.collect:f.write_text(json.dumps(record,indent=1)+'\n',encoding='ascii')
        assert record==json.loads(f.read_text())
        print('Replayed 428'if a.replay else 'Audited 428')
if __name__=='__main__':main()
