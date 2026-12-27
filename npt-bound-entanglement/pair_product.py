"""Check the corrected pair operator for every Schmidt spectrum, exactly."""
from pairs import BASIS, CTX, ONE, ZERO, make, psd, product, x, y
from pathlib import Path
import json


def positive(p):
    """Prove strict positivity on 0 < y < x < 1, or return False."""
    if min(p.coeffs())>0:
        return True
    terms=p.to_dict()
    a=min(i for i,j in terms)
    b=min(j for i,j in terms)
    # Factor out x^a y^b, then use squares when all exponents are even.
    step=2 if all((i-a)%2==0 and (j-b)%2==0 for i,j in terms) else 1
    t=CTX.from_dict({((i-a)//step,(j-b)//step):z for (i,j),z in terms.items()})
    n=max(i+j for i,j in t.monoms())
    m=max(j for i,j in t.monoms())
    # x^step = u/(1+u), y^step = x^step v/(1+v); clear denominators.
    # Reuse x,y here as polynomial names for u,v.
    f=sum(z*x**(i+j)*(1+x)**(n-i-j)*y**j*(1+y)**(m-j) for (i,j),z in t.terms())
    return min(f.coeffs())>0


def corrected():
    P,R,d=make((ONE,x,y))
    U,V,e=make((ONE,x,ZERO))
    inside=[i for i,(a,b) in enumerate(BASIS) if 2 not in a+b]
    assert len(inside)==16
    Z=[[ZERO]*81 for _ in range(81)]
    for i,j in product(inside,repeat=2):
        Z[i][j]=d*(U[i][j]-V[i][j])
    return ( [[4*e*P[i][j] for j in range(81)] for i in range(81)],
             [[4*e*R[i][j]+Z[i][j] for j in range(81)] for i in range(81)] )


def test():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    P,K=corrected()
    info={}
    for sign,name in [(-1,'P-K'),(1,'P+K')]:
        H=[[P[i][j]+sign*K[i][j] for j in range(81)] for i in range(81)]
        info[name]=psd(H,name,positive=positive)
        assert sum(len(c['pivots']) for c in info[name])==(72 if sign==-1 else 81)
    Path(__file__).with_name('pair_product.json').write_text(json.dumps(info,indent=1)+'\n',encoding='utf8')
    print('CORRECTED PAIR CERTIFICATE PASS')


if __name__=='__main__':
    test()
