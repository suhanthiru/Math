from pathlib import Path
from types import ModuleType
source=Path(__file__).with_name("baseline14.py").read_text()
def prune(s,key):
    if key=='C':
        return s.replace('if B<=8 and not any','if False and not any')
    if key=='T':
        return s.replace('if x==1:', 'if False:')
    if key=='A':
        return s[:s.index('                            fills=[]')]+s[s.index('                            if not can_schedule'):]
    if key=='H':
        return s.replace('if Wrow>2 and l<=10','if False and l<=10')
    if key=='D':
        return s.replace('if B<=10 and not double_allocation','if False and not double_allocation')
    if key=='P':
        return s.replace('if k>=4:', 'if False:')
    if key=='E':
        return s.replace('if k>=3 and j and','if False and')
    if key=='S':
        return s.replace('if not can_schedule','if False and not can_schedule')
    if key=='K':
        return s.replace('if H==0:', 'if True:')
    if key=='G':
        return s.replace('if x==0 and delta<k-1:', 'if False:')
    if key=='V':
        return s.replace('max(M,paircost,pay)','max(M,paircost)')
    if key=='F':
        return s.replace('while s+L<=n:', 'while False:')
    if key=='M':
        return s.replace('while 2*h+2<=s-1 and','while 2*h+2<=s-1 and').replace('if h<a+1 else','if False else')
    if key=='Q':
        return s.replace('q=max(q,r+min(0,x)-delta)','pass')
    if key=='W':
        return s.replace('maxweight=E-(q-1)*l','maxweight=E')
    if key=='R':
        return s.replace('if Bmax>14:', 'if Bmax>8:')
    raise ValueError(key)

def run(skip,lo,hi):
    src=source
    for key in skip:
        src=prune(src,key)
    mod=ModuleType("test")
    exec(compile(src,"baseline14.py","exec"),mod.__dict__)
    for r in range(hi,lo-1,-1):
        a=mod.Bounds(r)
        gaps=list(a.run())
        if gaps:
            print(skip,'fails',r,gaps[0],flush=True)
            return False
    print(skip,'ok',flush=True)
    return True
if __name__=='__main__':
    import sys
    skip=''
    for key in sys.argv[1]:
        if run(skip+key,int(sys.argv[2]),int(sys.argv[3])):
            skip+=key
