"""Restore omitted local records using the extended connector search.
A complete run of the current local_gen.py already includes these passes.
"""
from pathlib import Path
import json,gzip,sys,shutil
from check_local import tuples,must,verify

def repair(n):
    import local_gen
    archive=Path(f'cert/rooted{n}.jsonl.gz')
    result=Path(f'.work/complete_{n}.jsonl.gz')
    log=[]
    with gzip.open(archive,'rb') as old,open(result,'wb') as file,gzip.GzipFile(
            fileobj=file,mode='wb',mtime=0,filename='',compresslevel=5) as out:
        line=old.readline()
        with open(f'data/prime{n}.jsonl') as file_in:
            for i,s in enumerate(file_in):
                if line:
                    j=int(line.split(b',',1)[0][1:])
                    must(j>=i)
                if line and j==i:
                    out.write(line)
                    line=old.readline()
                else:
                    E=tuples(s)
                    raw,stats,t=local_gen.one((i,E,False))
                    if not raw:raise ValueError(stats)
                    k,T,F=json.loads(raw)
                    must(k==i)
                    verify(n,E,(T,F))
                    out.write((raw+'\n').encode('ascii'))
                    log.append(i)
                    print('RESTORED',i,dict(stats),round(t,2),flush=True)
            must(not line)
    if log:
        backup=Path(f'.work/partial_{n}.jsonl.gz')
        if not backup.exists():shutil.copyfile(archive,backup)
        shutil.copyfile(result,archive)
    print('COMPLETED',n,'insertions',log)
if __name__=='__main__':repair(int(sys.argv[1]))
