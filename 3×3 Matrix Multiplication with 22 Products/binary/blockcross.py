"""Rank-11 block test. Rebuild the 801 output lists and check 729 entries per list."""
from pathlib import Path
import hashlib,subprocess,tempfile,sys,json,os
from geo import basis,span,bits,tab,tr,perp
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from catalogue import collisions
ROOT=Path(__file__).resolve().parent
def verify87(s):
    assert len(s)==11
    cols=[0]*81
    for a,b,c in s:
        assert a and not a&79 and b and not b&7 and c and not c&73
        for j in bits(b):
            for k in bits(c):cols[9*j+k]^=a
    for j in range(9):
        for k in range(9):
            x=1<<(3*(k%3)+j//3) if j%3==k//3 and k%3 and j//3 else 0
            assert cols[9*j+k]==x
    assert not list(collisions([(a,b,tr(c))for a,b,c in s]))
    return sorted([sum(x[0]==a for x in s)for a in set(x[0]for x in s)])
def main():
    if not __debug__:raise ValueError('enable assertions')
    R=list(tab())
    assert [i for i,b,s in R if len(s)==5 and b<12]==[87]
    assert [i for i,b,s in R if len(s)==4 and b<15]==[248,249,268]
    assert R[87][1]==11 and all(R[i][1]==14 for i in (248,249,268))
    assert set(span(R[87][2]))==set(span([1,2,4,8,64]))
    assert set(span(R[268][2]))==set(span([1,2,32,256]))
    for i in (248,249):assert set(range(8))<=set(span(R[i][2]))
    with tempfile.TemporaryDirectory(prefix='block_',dir=ROOT)as temp:
        d=Path(temp)
        exe=d/('suball.exe'if os.name=='nt'else'suball')
        subprocess.run(['rustc','-Awarnings','-O','--edition=2021',str(ROOT/'suball.rs'),'-o',str(exe)],cwd=d,check=True)
        p=d/'projected87.txt'
        log=subprocess.check_output([str(exe),'87',str(p)],text=True,cwd=d).strip()
        print(log,flush=True)
        assert log=='slot 87 tree 48949 raw 2670 profiles 54 hash cb4dfcc34350f73e totals [11150, 4482, 12, 801]'
        assert p.read_bytes()==(ROOT/'projected87.txt').read_bytes()
        hist={}
        for row in p.read_text().splitlines():
            v=list(map(int,row.split()));assert len(v)==33
            s=list(zip(v[::3],v[1::3],v[2::3]))
            key=''.join(map(str,verify87(s)))
            hist[key]=hist.get(key,0)+1
        assert sum(hist.values())==801
        out=dict(enumeration=log,sha256=hashlib.sha256(p.read_bytes()).hexdigest(),multiplicities=hist,hits=0)
        f=ROOT/'proofs'/'blockcross.json'
        if '--collect'in sys.argv:f.write_text(json.dumps(out,indent=2)+'\n',encoding='ascii')
        assert json.loads(f.read_text())==out
        print(out)
if __name__=='__main__':main()

