from full8 import *
clib=ct.CDLL(str(Path("tmp/compress.dll").resolve()))
masks0=[
[65,67,75,76,77,78,79,80,81,83,90,92,93],
[65,76,77,78,79,80,81,92,93],
list(range(64,84))+list(range(88,96)),
[65,67,75,76,77,78,79,80,81,82,83,89,90,91,92,93,94,95],
list(range(64,96)),
list(range(70,84))+list(range(87,96))+[65,66,67],
[76,77,78,79,80,81],
[65,77,80,92],
[65,75,76,78,81]]
def packZ(U,sel):
    assert max(sel)<128 and 0<len(sel)<=64
    w=np.zeros(len(U),np.uint64)
    for j,i in enumerate(sel):w|=((U[:,i//64]>>(i%64))&1)<<j
    return w
def compact(a,Z,sel,out):
    n=a.N;m=len(a.E)
    mask=np.array([sum(1<<(i%64) for i in sel if i//64==j) for j in range(2)],np.uint64)
    pins=np.argmin(a.dx,axis=0).astype(np.int32)
    cls=np.empty(n,np.int32);dc=np.empty((n,9),np.uint8);reps=np.empty(n,np.int32)
    slack=np.empty(m,np.uint8);edges=np.empty(m,np.uint64);stats=np.zeros(8,np.int32)
    cnt=clib.compress(n,m,ptr(Z),ptr(a.E),ptr(mask),ptr(a.dx),ptr(pins),ptr(cls),ptr(dc),ptr(reps),ptr(slack),ptr(edges),ptr(stats))
    print('compact',out,'bits',len(sel),stats.tolist(),a.now(),flush=True)
    assert cnt>0
    dc=dc[:cnt];reps=reps[:cnt]
    Y=packZ(Z[reps],sel)
    P=packZ(Z[pins],sel)
    unsat=np.flatnonzero(np.any(np.bitwise_count(P^Y[:,None])>dc,axis=1))
    badp=0
    for i in range(9):
        for j in range(i):
            h=np.bitwise_count(P[i]^P[j])
            badp+=np.count_nonzero(dc[:,i]+dc[:,j]<h)
    print('pin conflicts',badp,'old label conflicts',len(unsat),flush=True)
    if badp>0:return
    compact=edges[:stats[3]]
    compact.sort(kind='quicksort')
    keep=np.r_[True,(compact[1:]>>3)!=(compact[:-1]>>3)]
    U=compact[keep]
    E=np.empty((len(U),3),np.int32)
    E[:,0]=U>>27
    E[:,1]=(U>>3)&((1<<24)-1)
    E[:,2]=U&7
    x,y,d=E.T
    bad=np.flatnonzero(np.bitwise_count(Y[x]^Y[y])>d)
    print('edges',len(E),'bad',len(bad),'distribution',np.bincount(E[:,2]).tolist(),a.now(),flush=True)
    np.savez('tmp/'+out+'.npz',cls=cls,dc=dc,Y=Y,P=P,E=E,sel=sel,bad=bad,unsat=unsat)
def run(prior='chain2',*ids):
    a=Full(32);a.C=a.D=a.Y=a.dy=None
    z=np.load('tmp/'+prior+'.npy');Z=a.P[z].copy() if z.ndim==1 else z
    assert z.min()>=0
    for i in ids:compact(a,Z,masks0[i],f'cx_{prior}_{i}')
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
