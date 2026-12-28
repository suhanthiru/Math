"""Run the complete deterministic five-replica derivative rank certificate."""
from jet_lower5 import *
from jet_spectra5 import spectator_table
from hilbert_spin5 import certificate
import hashlib,sys
def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    t=perf_counter()
    print(sys.version, 'numpy',np.__version__,'python-flint',flint.__version__)
    certificate()
    for k in [2,3]:
        active_table(k)
        table=np.load(tmp/('active%d.npz'%k))['table']
        assert table.shape=={2:(357,9),3:(12664,171)}[k]
        print('active table',k,'sha256',hashlib.sha256(table.tobytes()).hexdigest())
    for k,h,d in [(1,'B',2),(1,'A',3),(2,'B',23),(2,'A',59),(3,'B',381)]:
        assert spectator_table(k,h).shape[1]==d
    for k in [2,3]:brief(k)
    assert image(False)==142 and image(True)==48
    for seed,bs in [(45614,180),(71062,160)]:
        print('seed',seed,'batch',bs,flush=True)
        assert test(seed=seed,bs=bs)==760
    print('common kernel lower bound',1756+760-142-48,'seconds',perf_counter()-t,flush=True)
if __name__=='__main__':main()
