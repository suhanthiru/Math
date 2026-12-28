"""Independent exact five-chart spin-support verification, no search data."""
from spin_char5 import *
import flint,scipy,sys
def verify():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    t=perf_counter()
    print(sys.version,'numpy',np.__version__,'scipy',scipy.__version__,'python-flint',flint.__version__,flush=True)
    assert flint.fmpz(prime).is_prime() and flint.fmpz(m61).is_prime()
    show(5)
    build()
    sizes=build_all(compare=False,reuse=False,check=True)
    assert np.array_equal(sizes[:,:2],[[10544,1725],[11040,3212],[44064,16980],[42684,27280],[63993,44594]])
    D=run()
    assert np.array_equal(D,[[186771,159207,27564,7887],[186771,118279,68492,17658],
         [2921776,1427873,1493903,438656],[2921776,562788,2358988,1094324],[6555974,962477,5593497,2935696]])
    print('exact dimensions verified, chart-zero tangent',D[0,2],'minus 2326 from the separate derivative theorem gives',D[0,2]-2326,'seconds',perf_counter()-t,flush=True)
if __name__=='__main__':verify()
