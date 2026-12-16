"""Start the large constructive solver with an optional approximate map."""
import full8 as f
from pathlib import Path
import numpy as np
import sys
other=f.ct.CDLL(str(Path('tmp/resdef.dll').resolve()))
f.libh=other
f.wave.__globals__['libh']=other
real=f.Full.hint
def hinted(self):
    start=np.load('tmp/'+sys.argv[1]+'.npy')
    assert self.N==len(start)
    return start
if __name__=='__main__':
    if sys.argv[1]!='old':f.Full.hint=hinted
    f.main(*map(int,sys.argv[2:]))
