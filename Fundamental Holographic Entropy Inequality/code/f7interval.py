"""Local experiment for F7. Every occurrence of A on the left has weight 2."""
from encode import *
from listsearch import getvec
from verify import one_point
import sys
def null_vector():
    a=getvec('F7','real')
    return [q if m&1 else 0 for q,m in zip(a,masks(7))]
def trymap(v,k,mode,tag,force=False):
    n,L,R=terms(v,k)
    print('geometry',L,R,flush=True)
    stats,cert=solve(v,k,mode,cnf_path=Path('tmp')/(tag+'.cnf'),force=force,timeout=250,backend='cadical195')
    print(tag,stats,flush=True)
    if cert:Path('tmp/'+tag+'.json.gz').write_bytes(gzip.compress(json.dumps(cert).encode(),mtime=0))
if __name__=='__main__':
    v=null_vector()
    trymap(v,1,'real','a-real')
    trymap(v,1,'grid','a-unit')
