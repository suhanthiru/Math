"""Build a second graph generator from a local nauty 2.9.3 tarball.

Zig on Windows with the MinGW C runtime.  The Windows feature flags change
system headers, timing or stream I/O. No enumeration logic is edited.
"""
from pathlib import Path
import hashlib, re, tarfile, sys, os, subprocess

p = Path('.work')
f = p/'nauty.tar.gz'
if hashlib.sha256(f.read_bytes()).hexdigest()!='9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b':
    raise ValueError('wrong nauty archive')
with tarfile.open(f,'r:gz') as z: z.extractall(p,filter='data')
d=p/'nauty2_9_3'
for fname in ['nauty.h','gtools.h','naututil.h']:
    f=d/fname
    data=f.read_text(encoding='latin1')
    for name in ('HAVE_WAIT_H HAVE_PIPE HAVE_FORK HAVE_WAIT HAVE_SIGACTION HAVE_SIGPROCMASK HAVE_FLOCKFILE HAS_STDIO_UNLOCK HAVE_SETENV HAVE_ENDIAN_H HAVE_SYS_TIMES_H HAVE_GETRUSAGE HAVE_TIMES HAVE_FSEEKO HAVE_SYS_RESOURCE_H').split():
        data=re.sub(r'(?m)^(#define\s+'+name+r'\s+)1\b',r'\g<1>0',data)
    f.write_text(data,encoding='latin1')
for key,folder in [('ZIG_GLOBAL_CACHE_DIR','zigcache'),('ZIG_LOCAL_CACHE_DIR','ziglocal')]:
    os.environ[key]=str((p/folder).absolute())
for prog in sys.argv[1:] or ['genquarticg']:
    cmd=[sys.executable,'-m','ziglang','cc','-O3','-DNDEBUG','-DWORDSIZE=64','-DUSE_ANSICONTROLS=0',
         '-Wno-macro-redefined','-Wno-deprecated-declarations','-Wno-unused-result',
         prog+'.c','gtools.c','nauty.c','nautil.c','naugraph.c','schreier.c','naurng.c','-o','../'+prog+'.exe']
    subprocess.run(cmd,cwd=d,check=True)
