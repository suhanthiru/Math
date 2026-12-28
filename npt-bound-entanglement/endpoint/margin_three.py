"""Replay Tomar's certificate and prove a dyadic lower estimate on each
untransposed aaab block after the exact correction. See strict_three.py.
"""
from wedge_three import load
from strict_three import *
from fractions import Fraction
from contextlib import nullcontext


def replay():
    for file,digest in {
        DATA:HASH,
        'ep3core.py':'0f0d84a9ce257edbf9b0b6cbbff2690041fbd6aad18d139c8845e8edf547d450',
        'verify_perd.py':'98311b321bad13d2c2ea7d4b5469cc7c3ca519b96da17f78d74118297e7e1d62',
    }.items():
        assert sha256((BASE/file).read_bytes()).hexdigest()==digest
    D=load()
    sys.path.insert(0,str(BASE))
    import verify_perd as V

    def check(_,z,**kwargs):
        assert len(z)==len(D['types'])
        count=0
        ok=[]
        for M,T in zip(z,D['types'],strict=True):
            r=T['r']
            if T['rows']==['a a a b']:
                lower=Fraction(1023,1024*(1<<T['Zexp']))
                M=[[M[i][j]-lower*T['Znum'][r*i+j] for j in range(r)] for i in range(r)]
                ok.append(strict(M))
                count+=1
            else:
                ok.append(strict(M))
        print('aaab strengthened blocks',count,'total',len(ok),'failed',ok.count(False),flush=True)
        assert count==52 and all(ok)
        return ok

    V.mp=SimpleNamespace(get_context=lambda _:SimpleNamespace(Pool=lambda n:nullcontext(SimpleNamespace(map=check))))
    assert V.verify_file(str(BASE/DATA),1)
    print('Dyadic lower estimate holds on every untransposed aaab multiplier',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    replay()
