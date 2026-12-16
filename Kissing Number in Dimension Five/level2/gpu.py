"""Configure CuPy from optional project-local CUDA wheels. Only used for numerical search."""
from pathlib import Path
import os, sys, time
root=Path(__file__).resolve().parent
cuda=Path(sys.prefix)/'Lib'/'site-packages'/'nvidia'
cache=root/'scratch'/'cupy'
cache.mkdir(exist_ok=True)
os.environ.update(CUPY_CACHE_DIR=str(cache),CUDA_CACHE_PATH=str(cache),TEMP=str(cache),TMP=str(cache))
handles=[]
if os.name=='nt' and cuda.exists():
    bins=list(cuda.glob('*/bin'))
    for p in bins:handles.append(os.add_dll_directory(str(p)))
    os.environ['PATH']=os.pathsep.join(list(map(str,bins))+[os.environ.get('PATH','')])
    os.environ['CUDA_PATH']=str(cuda/'cuda_runtime')
import cupy as cp
def sync(): cp.cuda.get_current_stream().synchronize()
def memory():
    print('GPU free/total',*[round(x/2**30,2) for x in cp.cuda.runtime.memGetInfo()],flush=True)
if __name__=='__main__':
    import numpy as np
    memory()
    print('CUDA',cp.cuda.runtime.driverGetVersion(),cp.cuda.runtime.runtimeGetVersion())
    A=cp.asarray(np.random.default_rng(4).normal(size=(4096,4096)))
    print(float((A*A).sum()))
    for t in ('d','f','e'):
        G=A.astype(t);C=G.T@G
        sync(); t0=time.monotonic()
        for _ in range(5):C=G.T@G
        sync();print(t,2*5*4096**3/(time.monotonic()-t0)/1e9,'GFLOPs',flush=True)
    memory()
