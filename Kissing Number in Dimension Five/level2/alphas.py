"""Screen small alphabets at a prescribed angular degree."""
from conditional import *
import gc
from contextlib import redirect_stdout
from pathlib import Path
def process(file,d,mode,step):
    r=int(file[-1])
    tag='abc'+file+'d'+str(d)+mode
    opt=parser().parse_args([str(d),str(d+2*r-2),tag,'--radials',str(r),
         '--data',file,'--edge','-1','--buckets','--threads','2','--mu','0.00005',
         '--regp','.05','--steps',str(step),'--target','.0000001','--offset','.2',
         '--bias','.4','--tol','1.e-7','--reg','5.e-14','--refine','1'])
    if mode=='plain':opt.buckets=False
    if mode=='shell':opt.buckets=False;opt.slices=1
    log=BASE/'logs'/(tag+'.log')
    with log.open('w') as out,redirect_stdout(out):
        z=run(opt)
    f=np.load(BASE/'scratch'/(tag+'-state.npz'))
    print(file,d,mode,'k',int(f['k']),'min',float(f['best']),'primal',z.x[0]-.2,'dual adjusted',z.y[-1]-.4,'mass',z.x[1:].sum()/math.comb(43,4),flush=True)
    gc.collect()
if __name__=='__main__':
    for s in sys.argv[4:]:
        try:process(s,int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
        except Exception as e:print(s,type(e),str(e)[:150],flush=True)
