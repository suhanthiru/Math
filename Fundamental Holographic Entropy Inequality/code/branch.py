"""Search for a full model with a small set of SAT-selected seed values."""
from leaf import *
import os
fast=ct.CDLL(str(Path('tmp/bitsolve2.dll' if os.name=='nt' else 'tmp/bitsolve2.so').resolve()))

def records(job):
    assert job.solver.solve()
    model=job.solver.get_model()
    ids,vals=[],[]
    for x,(I,U) in job.nodes.items():
        if len(I)==1:continue
        ids.append(x)
        vals.append(next(z for z,v in zip(I,U) if model[abs(v)-1]==v))
    return np.array(ids,np.int32),np.array(vals,np.int32)
def branch(job,ids,vals,cap=7,mode=0,seed=0,seconds=180):
    D=job.d;C=job.c
    D[ids]=0
    D[ids,vals//64]=np.uint64(1)<<(vals%64).astype('uint64')
    C[ids]=1
    info=np.zeros(10,np.int32)
    t=time.monotonic()
    res=fast.bitsolve(job.N,len(job.Y),len(job.width),ptr(job.width),ptr(D),ptr(job.B),ptr(C),ptr(job.order),ptr(job.out),seed,cap,mode,seconds,ptr(info))
    print('backtrack',res,'init/fixed/steps/pops/current/scan/high/depth/conflicts',info[:9].tolist(),round(time.monotonic()-t,3),flush=True)
    if res==-1:job.save();return True
    np.savez(f'tmp/bstep_{seed}_{cap}_{mode}.npz',out=job.out,info=info)
    job.d[:]=job.D;job.c[:]=job.C
    return False

def solve(tag,seed,cap,mode=0,reps=5,dur=450,bad=90):
    job=Leaf(seed=seed,solver='g4')
    t=time.monotonic()
    for i in range(reps):
        ids,vals=records(job)
        n,info=job.collect(ids,vals,cap,bad,12|mode,5000)
        print(i,'seeds',len(ids),'trace',n,'stats',info,'time',time.monotonic()-t,flush=True)
        if n<0:return
        if not n or info[2]==5000:
            np.savez(f'tmp/lead_{tag}.npz',ids=ids,vals=vals)
            if branch(job,ids,vals,cap,mode,seed,min(220,int(dur-(time.monotonic()-t)))):return
            if time.monotonic()-t>=dur:return
            n,info=job.collect(ids,vals,cap,bad,12|mode,14000)
            if n<=0:return
        C=[];tmp=[]
        for x,z in job.events[:n].tolist():
            if x<0:
                if len(tmp)<350:C.append(tmp)
                tmp=[]
            else:tmp.append((x,z))
        if not C:return
        job.update(C)
        if time.monotonic()-t>=dur:return
if __name__=='__main__':solve(sys.argv[1],*map(int,sys.argv[2:]))
