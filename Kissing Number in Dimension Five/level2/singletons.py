"""Exact row reductions for a prescribed size N. No numerical linear algebra.
If F(x) denotes the doubled singleton row for (a,0), this checks
 F(x) + F(y) = 2 sum_{i even} binom(a,i) F_{i,0}({x,y})
in every inner product against every retained row. Frames use half lengths.
"""
import sys
from math import comb
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'universal'))
from zones import read_data
def check(deg):
    P=read_data(deg)
    def get(a,i,j):
        if i>=j:return P[a,0,i,j]
        return {(h,m,k,l):v for (h,k,m,l),v in P[a,0,j,i].items()}
    pols=terms=0
    for a in range(deg+1):
        I=list(range(0,a+1,2))
        for j in I:
            expected={i:{} for i in I}
            for (h,k,m,l),c in get(a,0,j).items():
                if k or l or (a-h-m)%2:raise ArithmeticError('unexpected row degree')
                r=(a-h-m)//2
                # The left side has two substitutions with opposite signs.
                # Odd combined powers of the second left column cancel.
                for y in range(h+1):
                    for z in range(m+1):
                        if (y+z)%2:continue
                        for t in range(r+1):
                            i=y+z+2*t
                            ex=(h-y,y,m-z,z)
                            v=c*comb(h,y)*comb(m,z)*comb(r,t)/comb(a,i)
                            expected[i][ex]=expected[i].get(ex,0)+v
            for i in I:
                target=get(a,i,j)
                if target!=expected[i]:
                    raise ArithmeticError((a,i,j,next((x,v) for x,v in expected[i].items() if target.get(x)!=v)))
                terms+=len(target);pols+=1
    print('PASS singleton reduction, degrees 0 through',deg,'polynomials',pols,'terms',terms)
if __name__=='__main__':check(int(sys.argv[1]) if len(sys.argv)>1 else 18)
