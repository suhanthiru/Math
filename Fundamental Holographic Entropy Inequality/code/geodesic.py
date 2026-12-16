"""Search under all terminal boxes with the original merged left side."""
from parity import *
from slice import support_solver
from greedy import Task

def hull(n,L,r=0,real=False):
    px=[sum(1<<i for i,c in enumerate(x) if c) for x in pins(n,L)]
    keep=np.zeros(1<<len(L),bool)
    for x,y in it.combinations(px,2):
        free=x^y
        t=free
        while t:
            keep[t^x]=True
            t=(t-1)&free
        keep[x]=True
    if real:
        X=enumerate_X(L,'real')
        keep[np.int32((X>0)@(1<<np.arange(len(L))))]=True
    for _ in range(r):
        k=np.flatnonzero(keep)
        for j in range(len(L)):keep[k^(1<<j)]=True
    t=np.flatnonzero(keep)
    w=np.array([a for _,a in L],np.uint8)
    return ((t[:,None]>>np.arange(len(L)) &1).astype(np.uint8)*w)
def run(r=0,real=False,tag='F7h',cap=4000):
    v=getvec('F7','full')
    n,L,R=terms(v)
    X=hull(n,L,r,real)
    if not compute(tag,'full',rec=v,domain=X,cap=cap):return
    with np.load(f'tmp/par_{tag}_full.npz') as g:
        Y,S,C,D,E=[g[k] for k in ('Y','S','C','D','E')]
    print('distribution',np.percentile(C,[0,10,20,30,40,50,60,70,80,90,99,100]),flush=True)
    for t in (5,15,60,500):
        keep=C<=t
        if sum(C[keep])>900000:break
        if support_solver(Y,S,C,D,E,L,R,keep,cf=50000) is False:return
        if keep.all():return
if __name__=='__main__':
    run(int(sys.argv[1]),bool(int(sys.argv[2])),sys.argv[3],int(sys.argv[4]))
