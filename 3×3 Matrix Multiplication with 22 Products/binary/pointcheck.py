"""Test completed wrun/rowrun records for all tangent lifts and modulo-4 lifts."""
from pathlib import Path
import argparse,struct,sys,ast
from collections import Counter
from hashlib import sha256
import tanscan
def entries(path,stop):
    for l in path.read_text(encoding='utf-8-sig').splitlines():
        if l.startswith('sat '):
            assert path.name=='wbench.log'
            h,seed,mask,v=l.split(' ',3)
            assert v[0]=='{' and v[-1]=='}'
            t=ast.literal_eval('['+v[1:-1]+']')
            for terms in t:
                yield ('pilot',seed),[x for tri in terms for x in tri]
        elif path.name=='wbench.log':continue
        else:
            seed,block,mask,*row=map(int,l.split())
            if block<stop:yield(seed,block),row
def export(paths,name,stop=1<<60,point=273):
    counts=Counter();rows=[]
    for path in paths:
        for key,row in entries(Path(path),stop):
            assert len(row)==63
            rows.append(struct.pack('<64H',point,*row))
            counts[key[0]]+=1
    data=b''.join(sorted(rows))
    Path(name).write_bytes(data)
    print('records',dict(counts),'SHA256',sha256(data).hexdigest(),flush=True)
    return len(rows)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('paths',nargs='+')
    a.add_argument('--stop',type=int,default=1<<60)
    a.add_argument('--point',type=int,default=273)
    a.add_argument('--out',default='pointtest.bin')
    a.add_argument('--export-only',action='store_true')
    v=a.parse_args()
    n=export(v.paths,v.out,v.stop,v.point)
    if n and not v.export_only:tanscan.scan(v.out)
