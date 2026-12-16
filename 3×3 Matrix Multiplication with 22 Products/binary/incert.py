"""Replay the equality orientation screen, plus a direct stabilizer check."""
from pathlib import Path
import hashlib,os,subprocess,tempfile
from geo import *
from h3side import study,passes
ROOT=Path(__file__).resolve().parent
def key(p):return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def direct(p):
    L=line_table()
    high={x:L[1,x,x+1][0] for x in range(2,512,2)if L[1,x,x+1][0] in (481,482,483)}
    assert Counter(high.values())=={481:72,482:36,483:96}
    act=[]
    for l in GL:
        if mul(l,1)!=1:continue
        for r in GL:
            if mul(1,r)!=1:continue
            f={x:mul(mul(l,x),r)&510 for x in high}
            assert set(f.values())==set(high)
            act.extend([f,{x:tr(y)&510 for x,y in f.items()}])
    assert len(act)==1152
    tot=Counter();hist=Counter()
    rows=p.read_text().splitlines()
    assert len(rows)==1469
    last=(0,0,0)
    for s in rows:
        parts=list(map(int,s.split()))
        a,b,c=trip=tuple(parts[:3])
        assert last<trip and a<b<c
        last=trip
        assert tuple(high[j]for j in trip)==tuple(parts[3:6])
        orb={tuple(sorted((g[a],g[b],g[c])))for g in act}
        assert len(orb)==parts[-1] and min(orb)==trip
        tot[tuple(sorted(parts[3:6]))]+=len(orb)
        hist[tuple(sorted(parts[3:6]))]+=1
    assert list(hist[k]for k in sorted(hist))==[95,129,233,69,215,317,18,64,175,154]
    assert list(tot[k]for k in sorted(tot))==[59448,91728,244800,45216,247680,327744,7140,59616,162432,137376]
    print('Direct stabilizer verified',sum(tot.values()),'labeled triples in',sum(hist.values()),'orbits')
def main():
    assert __debug__
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='incidence_') as t:
        d=Path(t);p=d/'triples.txt'
        f=d/('h3geo.exe' if os.name=='nt'else'h3geo')
        subprocess.run(['rustc','--edition','2021','-Awarnings','-O','-C','target-cpu=native',
                        str(ROOT/'h3geo.rs'),'-o',str(f)],check=True,cwd=d)
        subprocess.run([str(f),str(p)],check=True,cwd=d)
        assert key(p)==key(ROOT/'h3trips.txt')=='06f75b57012a715ff10cbc7d06c80ffd168d61a81d83880b526c9c267d11c1ce'
        direct(p)
        assert study(p)=={'survives':1244,'failed':148,'blocked at 483':77}
if __name__=='__main__':main()
