"""Interval cover for the extra conditional tests."""
from integer_maps import check
from cover_ratio import F,verify,cover,Path,sha256


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    P=[]
    for a,r in zip('acef',map(F,['1/3','2/5','433/1000','233/500'])):
        file=Path(__file__).resolve().with_name('ratio-'+a+'.npz')
        print('SHA256',sha256(file.read_bytes()).hexdigest())
        method=check if a in 'ef' else verify
        P.append((r,method(file,r)))
    cover(P,F(59,1000000))
