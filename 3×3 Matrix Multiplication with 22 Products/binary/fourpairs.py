"""Independent simple-point audit of the viable type-478 optima.

First regenerate their input with replay.py --replay c478. This program
checks every list modulo the line and tests all 127 first-factor directions.
"""
from pathlib import Path
from relation import extras
from upper import verify
from collections import Counter
import argparse, json, hashlib
ROOT=Path(__file__).resolve().parent
def main():
    if not __debug__:raise ValueError('enable assertions')
    p=argparse.ArgumentParser()
    p.add_argument('--collect',action='store_true')
    a=p.parse_args()
    line=[1,2,3]
    data=(ROOT/'projected478.txt').read_text(encoding='utf-8-sig').splitlines()
    rows=Counter();tests=Counter()
    used=[]
    for l in data:
        v=list(map(int,l.split()));s=list(zip(v[0::3],v[1::3],v[2::3]))
        assert len(verify(s,line))==18
        f=v[::3];m=f.count(4)
        assert all(0<x<512 and x%4==0 for x in f)
        assert 0<=m<=3
        assert len(set(f)-{4})==18-m
        rows[m]+=1
        if m>=3:continue
        used.append(l)
        q=extras(s,2,line)
        basis={(x,z,1<<j)for j,(x,y,z)in enumerate(s)}
        other=set(q)-basis
        assert len(q)==len(basis)+len(other)
        if m<2:assert not other
        else:
            h,k=[i for i,b in enumerate(f)if b==4]
            assert other=={(4,s[h][2]^s[k][2],(1<<h)|(1<<k))}
        tests[m]+=len(q)
    assert len(data)==1793 and len(used)==197
    assert rows[3]==1596 and rows[2]==180
    assert tests[2]==3420 and tests[0]+tests[1]==306
    assert used==(ROOT/'viable478.txt').read_text(encoding='utf-8-sig').splitlines()
    out={'distribution':{str(i):rows[i]for i in range(4)},'simple_counts':{str(i):tests[i]for i in range(3)},
         'sha256':hashlib.sha256(''.join(t+'\n'for t in data).encode('ascii')).hexdigest()}
    path=ROOT/'proofs'/'fourpairs.json'
    if a.collect:path.write_text(json.dumps(out,indent=1)+'\n',encoding='ascii')
    assert json.loads(path.read_text())==out
    print(out)
if __name__=='__main__':main()
