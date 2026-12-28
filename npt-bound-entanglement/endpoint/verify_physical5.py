"""Complete replay of the 2327-dimensional lower bound."""
from time import perf_counter
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    t=perf_counter()
    import verify_spin_support5 as spin
    import verify_jets5 as jets
    import phys_certificate5 as cert
    import phys_independent5 as tests
    spin.verify()
    jets.main()
    cert.verify_tensor()
    tests.independence()
    tests.independence(seed=71062,bs=160,k=4)
    print('verified kernel >= 2327, rank on chart 0 tangent <= 25237, seconds',round(perf_counter()-t,2),flush=True)
