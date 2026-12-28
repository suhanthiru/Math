"""Check all ordered words via the separate modular contractions."""
from pathlib import Path
import numpy as np
from audit_single import audit
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    path=Path(__file__).with_name('even4.npz')
    assert tuple(np.load(path)['a'])==(864,-432,264,-156,86,-9)
    for p in (10007,104729,131071):audit(path,p)
