"""Run full8 with conflicting simultaneous assignments deferred."""
import full8 as f
import sys
other=f.ct.CDLL(str(f.Path('tmp/defer.dll').resolve()))
f.libh=other
f.wave.__globals__['libh']=other
if __name__=='__main__':f.main(*map(int,sys.argv[1:]))
