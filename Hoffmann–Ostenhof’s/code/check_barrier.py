"""Exact replay, all positions, no SciPy or symmetry assumptions."""
from collections import Counter
from pathlib import Path
from check_weights import require
def main():
    n=14
    zero=Counter();total=0
    for line in Path('certificates/obstruction14.txt').read_text().splitlines():
        w,u=line.split()
        u=int(u)
        require(u>0 and len(w)==n and set(w)<=set('012'),'bad word/weight')
        require(all(w[i]!=w[i-1] for i in range(n)),'not proper')
        for s in (w,w[::-1]):
            for k in range(n):
                x=s[k:]+s[:k]
                total+=u
                for j in range(n):
                    S=tuple(i for i in range(n) if x[i]==x[j])
                    zero[j,S]+=u if x[j-1]==x[(j+1)%n] else -u
    require(total>0 and all(v==0 for v in zero.values()),'imbalance')
    print('n=14, total multiplicity',total,', zero balance for every marked mask.')
if __name__=='__main__':main()
