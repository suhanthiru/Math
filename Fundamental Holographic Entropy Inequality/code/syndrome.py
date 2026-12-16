"""Read primitive normals and audit parity signatures and crossing graphs exactly."""
from pathlib import Path
from itertools import combinations
from math import comb
from collections import Counter
import json,numpy as np
from encode import masks,vector

def profile(rows,n):
    q=np.array(rows,dtype=np.int32)
    assert q.shape==(len(rows),2**n-1)
    assert np.gcd.reduce(abs(q),axis=1).min()==1 and np.gcd.reduce(abs(q),axis=1).max()==1
    T=np.array([[(m>>i)&1 for i in range(n+1)] for m in masks(n)],dtype=np.int32)
    P=np.array([T[:,a]^T[:,b] for a,b in combinations(range(n+1),2)],np.int32).T
    bell=q@P
    odd=((q@T)%2).any(axis=1)
    assert np.array_equal(odd,(bell%2).any(axis=1))
    assert bell.min()>=0
    # K3 detection by precomputed later-neighbor masks
    M=masks(n)
    later=[sum(1<<j for j,b in enumerate(M) if j>i and a&b and a&~b and b&~a)
           for i,a in enumerate(M)]
    def is_2(s):
        while s:
            b=s&-s
            s-=b
            r=later[b.bit_length()-1]&s
            while r:
                w=r&-r
                r-=w
                if r&later[w.bit_length()-1]:return False
        return True
    Y=np.packbits(q<0,axis=1,bitorder='little')
    twocompat=[i for i,b in enumerate(Y) if is_2(int.from_bytes(b.tobytes(),'little'))]
    return dict(rows=len(rows),odd=np.where(odd)[0].tolist(),two_compatible=twocompat,
                nonzero_Bell_counts=dict(sorted(Counter(map(int,(bell>0).sum(axis=1))).items())))

def main():
    report={}
    for n in (2,3,4,5,6):
        rows=json.load(open(Path(f'sources/hec/data/n={n}/facets.json')))
        report[f'HEC-{n}']=profile(rows,n)
    report['JC25-31']=profile([vector(7,s) for s in Path('records/ju.txt').read_text().splitlines()],7)
    print(report)
    Path('records/syndrome.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
