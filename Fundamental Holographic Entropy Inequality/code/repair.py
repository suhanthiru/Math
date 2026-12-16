"""Repair hull suggestions using all ambient pairs. Only proof here is a checked table."""
from greedy import *
import json
reject=ct.CDLL(str(Path('tmp/bitsolve4.dll' if os.name=='nt' else 'tmp/bitsolve4.so').resolve()))

def reprop(job):
    N=job.N
    trace=np.empty((1,2),np.int32)
    stamp=np.zeros(N,np.int32)
    clen=ct.c_int(0)
    m=lib.propagate(N,len(job.E),ptr(job.E),ptr(job.P),ptr(job.S),ptr(job.C),ptr(job.D),2000,
                    ptr(trace),ct.byref(clen),len(trace),ptr(stamp))
    assert m<0
def run(steps=15):
    job=Task('F7h','full',v=getvec('F7','full'))
    job.save=lambda:None
    cuts=np.empty((20000,3),np.int32)
    u=packed(job.L,job.X)[:,0].copy()
    P=job.P[:,0].copy()
    t=time.monotonic()
    order=job.order(0,0)
    # Include necessary domains acquired from the larger cube.
    ids=np.int32((job.X>0)@(1<<np.arange(20)))
    with np.load('tmp/bac_F7.npz') as a:
        D=a['D'][ids];assert np.array_equal(a['Y'],job.Y)
    for q,(j,c) in enumerate(zip(job.S.tolist(),job.C.tolist())):
        ds=job.D[j:j+c]
        keep=ds[((D[q,ds//64]>>(ds%64).astype(np.uint64))&1)>0]
        job.D[j:j+len(keep)]=keep
        job.C[q]=len(keep)
    for attempt in range(steps):
        # arc code uses sorted domains
        if attempt:
            for s,c in zip(job.S.tolist(),job.C.tolist()):job.D[s:s+c].sort()
        reprop(job)
        if not job.run(0,1 if attempt==0 else 3,0,1000,25,order=order):
            print('no repair',attempt,flush=True);break
        v=P[job.out]
        bad=reject.reject64(job.N,ptr(u),ptr(v),ptr(cuts),len(cuts))
        print(attempt,'bad',bad,'t',time.monotonic()-t,flush=True)
        if bad==0:
            np.savez('tmp/hull_repaired.npz',X=job.X,Z=job.Y[job.out],ids=ids,out=job.out)
            break
        job.E=np.concatenate([job.E,cuts[:bad]])
        job.pref=job.out.copy()
if __name__=='__main__':run()
