"""Continue with a cached metric centred at a supplied certificate."""
from refine import *
if __name__=='__main__':
    base,prefix,inp,stem,eta=sys.argv[1:6]
    run(inp,stem,list(map(int,sys.argv[6:])),int(eta),base=base,prefix=prefix)
