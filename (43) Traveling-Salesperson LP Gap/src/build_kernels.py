"""Optional C acceleration. Run from the project root."""
import os,sys,subprocess
from pathlib import Path
p=Path('.work')
p.mkdir(exist_ok=True)
if os.name=='nt':
    cmd=[sys.executable,'-m','ziglang','cc']
    out=str(p/'kernels.dll')
    for key,folder in [('ZIG_GLOBAL_CACHE_DIR','zigcache'),('ZIG_LOCAL_CACHE_DIR','ziglocal')]:
        os.environ[key]=str((p/folder).absolute())
else:
    cmd=['cc','-fPIC']
    out=str(p/'kernels.so')
subprocess.run(cmd+['-O3','-std=c11','-shared','src/kernels.c','-o',out],check=True)
