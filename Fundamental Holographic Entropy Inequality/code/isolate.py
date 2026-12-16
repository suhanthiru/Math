from constrain import *
from compress import compact,masks0
import minispace as mini
def run(prior='chain2',part=0,index=0,solve=1):
    a=Full(32)
    X,A,B,idx=extra(a)
    Z=np.load('tmp/'+prior+'.npy')
    a.C=a.D=a.dx if False else None
    a.Y=a.dy=a.yoff=a.ystep=None
    errors=np.load('tmp/chain2errors.npz')['E']
    split=[0,0,1,1,2,2,3,2,1,1]
    keep={0:[0,2,3],1:[1],2:[0],3:[2],4:[3]}[part]
    U=Z.copy()
    U[6322248]=76391;U[6322536]=111202
    P=a.P[Z].copy()
    for (x,y,d),cluster in zip(errors,split):
        if cluster in keep:continue
        r=np.flatnonzero((a.E[:,0]==x)&(a.E[:,1]==y))
        assert len(r)==1 and a.E[r[0],2]==d
        a.E[r[0],2]+=2
    sel=sorted(set(masks0[index]))
    tag=f'i_{prior}_{part}_{index}'
    compact(a,P,sel,'cx_'+tag)
    a.E=a.dx=None
    del X,P,U,Z
    if not Path('tmp/cx_'+tag+'.npz').is_file():return
    one(a,idx,B,tag)
    if solve and Path('tmp/cd_'+tag+'.npz').is_file():
        mini.build(tag,phase=solve-1)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
