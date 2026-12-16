"""Prefer the near table at neighbors as well as the chosen point."""
from fullguide import *
other=f.ct.CDLL(str(Path('tmp/follow.dll').resolve()))
f.libh=other
f.wave.__globals__['libh']=other
if __name__=='__main__':
    f.Full.hint=hinted
    f.main(*map(int,sys.argv[2:]))
