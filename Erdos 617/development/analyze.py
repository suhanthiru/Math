from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check15 import *

source=Path(__file__).resolve().parent.joinpath('check15.py').read_text()
source=source[source.index('def feasible'):source.index('def verify')]
source=source.replace('return d,v,H,states[m,H,light],budget','yield d,v,H,states[m,H,light],budget')
exec(source)

def show(r,k,s,lim,q,gamma,W,x=1):
    from collections import Counter
    args=(r,k,k*r+x,s,lim,q,gamma,W)
    allcases=list(feasible(*args))
    print(args,len(allcases))
    counts=Counter((sum(v),d,H) for d,v,H,*_ in allcases)
    for a in counts:
        lst=[(v,lo,m,m-lo) for d,v,H,lo,m in allcases if (sum(v),d,H)==a]
        print(a,len(lst),max(lst,key=lambda x:x[-1]))
    return allcases

if __name__=='__main__':
    for s in [16,17]:
        show(15,6,s,750,13,1,3)
