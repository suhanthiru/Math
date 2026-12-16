from lazy import *
walkdll=ct.CDLL(str(Path('tmp/walk.dll' if os.name=='nt' else 'tmp/walk.so').resolve()))
def trywalk(path,tag,seq=0,dur=40,rounds=8):
    a=Lazy()
    P=np.array(a.P,dtype=np.uint64)
    x=np.load('tmp/'+path+'.npy')
    t=time.monotonic()
    for j in range(rounds):
        out=np.empty_like(x)
        stats=np.zeros(12,np.int32)
        mode=(1,0,3,1,2,0)[j%6]
        n=walkdll.walk_repair(a.N,len(a.Y),len(a.width),ptr(a.width),
            ptr(a.D),ptr(a.B),ptr(a.C),ptr(P),ptr(x),ptr(out),seq+j,mode,2500000,dur,ptr(stats))
        print(j,mode,n,stats[:7].tolist(),round(time.monotonic()-t,2),flush=True)
        if n<0:return
        x=out
        np.save(f'tmp/{tag}.npy',x)
        if not n:
            a.out=out;a.save()
            return
if __name__=='__main__':trywalk(*sys.argv[1:3],*map(int,sys.argv[3:]))
