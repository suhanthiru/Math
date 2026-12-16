"""Order by pruned domain size after propagation."""
import full8 as f
import sys
other=f.ct.CDLL(str(f.Path('tmp/resort.dll').resolve()))
f.libh=other
f.wave.__globals__['libh']=other
if __name__=='__main__':f.main(*map(int,sys.argv[1:]))
