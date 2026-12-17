"""Replay the unrestricted rank-16 two-high row classification with controls."""
import subprocess,hashlib,tempfile,os,struct,sys,json,re
from pathlib import Path
from splitrows import generate_rows
from split16 import generate
from splitline import graph
from splitfinal import write
from geo import tr,rank
from collections import Counter
from catalogue import residual,collisions
ROOT=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def vectors(p):
    q=Counter()
    for tup in struct.iter_unpack('<69H',p.read_bytes()):
        s=list(zip(tup[::3],tup[1::3],tup[2::3]))
        out=[(a,b,tr(c))for a,b,c in s]
        assert len(s)==23 and all(0<a<512 for a in tup)
        assert not residual(out)
        assert not list(collisions(out))
        h=sum(rank(a&504)==2 for a,b,c in s)
        assert h>=2
        q[23-sum(a<8 for a,b,c in s),h]+=1
    return sorted([a,b,n]for (a,b),n in q.items())
def check_work(p,rows):
    lines=p.read_text(encoding='ascii').splitlines()
    assert len(lines)==len(rows)>0
    last=Counter()
    for j,(line,a)in enumerate(zip(lines,rows)):
        v=line.split()
        assert list(map(int,v[:3]))==[j,a[1],a[2]]
        cur=Counter({k:int(u)for k,u in re.findall(r'(\w+): (\d+)',line)})
        assert cur['sets']==j+1 and cur['flips']>=cur['full']
        assert cur['consistent']<=cur['projs'] and cur['assignments']>=cur['consistent']
        assert all(cur[k]>=last[k]for k in cur if k!='hash')
        last=cur
    return dict(last)
def main():
    if not __debug__:raise RuntimeError('assertions required')
    save='--collect'in sys.argv
    r={}
    cases=generate(r,9)
    assert len(cases)==2776
    assert json.dumps(cases).encode('ascii')==(ROOT/'splitwide.json').read_bytes()
    r['paired']=digest(ROOT/'splitwide.json')
    sizes=Counter(2+sum(sum(map(len,graph(s)))for v,s in l)for d,e,z,w,l in cases)
    assert max(sizes)==22
    r['sizes']={str(i):n for i,n in sizes.items()}
    rows=generate_rows(cases,6)
    assert max(a[1]for a in rows)==21
    assert len(rows)==8658
    with tempfile.TemporaryDirectory(prefix='widecert_',dir=ROOT)as t:
        d=Path(t)
        def build(src):
            exe=d/(src+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','-Awarnings','-O','--edition=2021','-C','target-cpu=native',str(ROOT/(src+'.rs')),'-o',str(exe)],cwd=d,check=True)
            return exe
        new=build('rowgeneral');old=build('rowrestore')
        for n in (17,18,19,21,20):
            a=[s for s in rows if s[1]==n]
            f=d/f'sub{n}.txt';write(f,a)
            assert f.read_bytes()==(ROOT/f'widesub{n}.txt').read_bytes()
            log=d/f'run{n}.work';data=d/f'run{n}.bin'
            result=subprocess.check_output([str(new),str(f),'1',str(log),str(data)],cwd=d,text=True)
            assert result.startswith('done full=true') and 'HIT'not in result
            print(result.strip(),flush=True)
            assert log.read_bytes()==(ROOT/f'gen{n}.work').read_bytes()
            summary=check_work(log,a);h=vectors(data)
            assert sum(v for i,j,v in h)==summary['flips']
            r[str(n)]=dict(counts=summary,sets=digest(f),work=digest(log),full=digest(data),direct=h)
            if n<=18:
                other=d/f'tiny{n}.txt';alt=d/f'alt{n}.work'
                b=[s for s in a if s[2]==n-14]
                write(other,b)
                s=subprocess.check_output([str(old),str(other),'1',str(alt)],text=True,cwd=d)
                assert 'HIT'not in s and s.strip().endswith('done full=true')
                obs=alt.read_text(encoding='ascii').splitlines()
                assert len(obs)==len(b)
                val=log.read_text(encoding='ascii').splitlines()[len(b)-1]
                def extract(z):return {k:int(u)for k,u in re.findall(r'(\w+): (\d+)',z)}
                x,y=extract(obs[-1]),extract(val)
                for k in ('sets','dirs','consistent','assignments','matchable','full','flips'):assert x[k]==y[k]
                r[str(n)]['old']=x
    f=ROOT/'proofs'/'splitwide.json'
    if save:f.write_text(json.dumps(r,indent=1)+'\n',encoding='ascii')
    assert json.loads(f.read_text(encoding='ascii'))==r
    print('Replay matched all sets. No W.',flush=True)
if __name__=='__main__':main()

