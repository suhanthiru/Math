"""Exact spectral gaps for the tensor certificate. See neighborhood.md."""
from pairs import ONE, ZERO, BASIS, x, y, make, psd, product
from audit_pair import certify
from pathlib import Path
import json


def prove_positive(p):
    if not p:
        return False
    try:
        certify(p)
        return True
    except AssertionError:
        return False


def test():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    P,R,d,S=make((ONE,x,y),True)
    U,V,e=make((ONE,x,ZERO))
    idx=[i for i,(a,b) in enumerate(BASIS) if 2 not in a+b]
    Z=[[ZERO]*81 for _ in range(81)]
    for i,j in product(idx,repeat=2):
        Z[i][j]=d*(U[i][j]-V[i][j])
    def matrix(a,b,c):
        return [[e*(a*P[i][j]+4*b*R[i][j]-c*y**2*S[i][j])+b*Z[i][j]
                 for j in range(81)] for i in range(81)]
    out={}
    for name,H in [('gap_lower',matrix(3,1,0)),('gap_upper',matrix(4,-1,1))]:
        out[name]=psd(H,name,positive=prove_positive)
    Path(__file__).with_name('gap.json').write_text(json.dumps(out,indent=1)+'\n',encoding='utf8')
    print('PAIR GAP PASS')


if __name__=='__main__':
    test()
