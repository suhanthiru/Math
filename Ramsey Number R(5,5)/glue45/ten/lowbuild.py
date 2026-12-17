"""Discover low-side prices after the full regular neighbourhood list has been collected."""
from weights import Dual,dump,np
import sys
from pathlib import Path
from priceaudit import price
from io import StringIO

def hosts(file):
    for i,line in enumerate(Path(file).read_text().splitlines()):
        n,*masks=map(int,line.split())
        if n!=21 or len(masks)!=n:raise ValueError('order')
        yield i,tuple(masks)

def prepare(labels,output):
    failed=[]
    with Path(output).open('w',newline='\n') as out:
        for i,row in hosts(labels):
            base=np.array([[(r>>j)&1 for j in range(21)] for r in row])
            bound=7 if max(map(int.bit_count,row))==12 else 19
            model=Dual(base,1,price=5)
            p,words,num,its,opt=model.optimize(bound+0.9999,100)
            src=StringIO()
            dump(src,base,words)
            src.seek(0)
            value=None
            if words:
                _,value=price(src,row,5,0,1,10**15)
            if value is None or value>bound:failed.append((i,bound,value))
            print(i,bound,value,len(words),round(p,6),its,num,round(opt,6),flush=True)
            out.write(src.getvalue());out.flush()
    if failed: raise ValueError(('Uncovered graphs',failed))
    print('All price rows generated. Fresh replay still required.')
if __name__=='__main__':prepare(*sys.argv[1:])
