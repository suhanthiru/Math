"""Run the exact tests at the prescribed size 43 on the enlarged grid table.
Call with --export only to freeze a local numerical result. All proof tests
use the frozen input. No Julia or CUDA installation is needed.
"""
import hashlib,sys,subprocess,argparse
from pathlib import Path
BASE=Path(__file__).resolve().parent
def run(o):
    name=o.name
    root=BASE.parent
    file='level2/certificates/'+name+'.npz'
    if o.export:
        import numpy as np
        a=np.load(BASE/'scratch'/(name+'-best.npz'))
        if (root/file).exists():raise FileExistsError(file)
        np.savez_compressed(root/file,**{k:a[k] for k in a.files if k!='k'})
    print('input',file,hashlib.sha256((root/file).read_bytes()).hexdigest(),flush=True)
    tests=[('allslice','bins',''),('sliceexact','slices','1'),('starcheck','profiles',''),
           ('countcheck','counts','level2/certificates/counts1.json')]
    for lab in ['lens2','lens48','lens46']:tests.append(('lenscheck',lab,'level2/certificates/'+lab+'.json'))
    for lab in ['flags_small','flags_four','flags_mid']:tests.append(('flagcheck',lab,'level2/certificates/'+lab+'.json prove'))
    tests.extend([('linkcheck','links','7 near,wide,far prove'),('oppositeverify','opposite','--strict'),
                  ('capver','caps','3 199,182,203,210,224,127,122,117'),
                  ('auxiliary','aux',f'9 9 {o.threads}'),('gridcheck','grid',f'{o.d1} {o.d2} {o.threads}')])
    if o.triples:tests.append(('tristarcheck','triple','level2/certificates/tristar.json prove'))
    if o.independent:tests.extend([('rootexact','rootalt','9 flint'),('harmonicint','harmalt','9 flint')])
    failed=[]
    for script,tag,args in tests:
        f=BASE/'logs'/(name+tag+'.log')
        f.parent.mkdir(exist_ok=True)
        command=[sys.executable,'-B','-u',str(BASE/(script+'.py')),file,*args.split()]
        with f.open('wb') as s:
            rc=subprocess.run(command,stdout=s,stderr=subprocess.STDOUT,cwd=root).returncode
        tail=f.read_text('utf-8',errors='replace').splitlines()[-1:]
        print(tag,rc,str(tail)[:155],flush=True)
        if rc:failed.append((script,rc))
    if failed:raise ArithmeticError(failed)
    print('PASS',name,len(tests),'exact replay commands')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('name',nargs='?',default='fg1420b')
    p.add_argument('--export',action='store_true')
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--d1',type=int,default=14)
    p.add_argument('--d2',type=int,default=20)
    p.add_argument('--independent',action='store_true')
    p.add_argument('--triples',action='store_true')
    run(p.parse_args())
