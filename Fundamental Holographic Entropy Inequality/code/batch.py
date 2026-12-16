"""Small controls and first bounded batch. Run from repository root."""
from encode import solve,terms,vertices,vector
from verify import verify,read,import_hip,one_point
from pathlib import Path
import json,gzip,time,sys,subprocess

MMI=vector(3,"AB+AC+BC>=A+B+C+ABC")
E22=vector(4,"2AB+BC+AC+BD+AD>=2A+2B+C+ABC+D+ABD")
E23=vector(3,"A+B+C+ABC>=AB+AC")
U6=vector(6,"AB+AC+AD+AE+AF+BC+BD+BE+BF+CD+CE+CF+DE+DF+EF+ABC+DEF+ABCDE+ABCDF+ABCEF+ABDEF+ACDEF+BCDEF>=4A+4B+4C+4D+4E+4F+ABCD+ABCE+ABCF+ADEF+BDEF+CDEF+3ABCDEF")
OUT=Path('certificates')
REC=Path('records')

def attempt(tag,v,mode='full',k=1,reduced=False,cnf=False,subset=None,seconds=60):
    f=OUT/(tag+'.json.gz')
    stats,cert=solve(v,k,mode,reduced=reduced,subset=subset,timeout=seconds,backend='g4',
                    table_path=f,cnf_path=OUT/(tag+'.cnf') if cnf else None)
    if cert:
        stats['check']=verify(read(f),allpairs=len(cert['table'])<=700,
                                expected=(v,k,mode,reduced))
        stats['file']=f.name
    stats.update(name=tag)
    print(tag,stats,flush=True)
    return stats

def controls():
    stats=[]
    for tag,v,mode,k,red,goal in [
        ('mmi',MMI,'full',1,False,'SAT'),
        ('e22red',E22,'real',1,True,'UNSAT'),
        ('e22',E22,'full',1,False,'SAT'),
        ('e22grid',E22,'grid',1,False,'SAT'),
        ('e23',E23,'real',1,False,'UNSAT'),
        ('e23x2',E23,'full',2,False,'SAT')]:
        r=attempt(tag,v,mode,k,red,goal=='UNSAT')
        assert r['status']==goal
        if goal=='UNSAT':
            r['vector']=v
            r['local']=[x for x in vertices(terms(v)[1],'real') if one_point(v,x,reduced=red) is None]
        stats.append(r)
    src=Path('sources/hip/certificates/maps/2U6_realizable_integer.tsv')
    z=[0]*17+[1]*6
    assert one_point(U6,z) is None
    r=attempt('u6local',U6,cnf=True,subset=[tuple(z)])
    assert r['status']=='UNSAT'
    r.update(vector=U6,local=[z])
    stats.append(r)
    d=import_hip(src,U6,2)
    (OUT/'u6x2.json.gz').write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    check=verify(d,allpairs=True,expected=(U6,2,'real',False))
    print('2U6 independent',check,flush=True)
    assert check['pairs']==167910
    stats.append(dict(name='u6x2',file='u6x2.json.gz',check=check,status='SAT',mode='real',k=2))
    (REC/'controls.json').write_text(json.dumps(stats,indent=2)+'\n')

def batch(name):
    stats=[]
    for u in json.loads((REC/(name+'.json')).read_text()):
        v=u['vector']
        # Try the primitive fully unit grid with the incompatibility retraction.
        # On any unsuccessful attempt also try the merged and realizable domains.
        for mode in ('unit','equal','real'):
            tag=f"n{u['n']}_{u['row']}_{mode}"
            r=attempt(tag,v,mode,seconds=24)
            r.update(row=u['row'],proof_scale=u['scale'])
            stats.append(r)
            (REC/(name+'-results.json')).write_text(json.dumps(stats,indent=2)+'\n')
            if r['status']=='SAT':break

if __name__=='__main__':
    OUT.mkdir(exist_ok=True)
    for task in sys.argv[1:] or ['controls','first','five']:
        if task=='controls':controls()
        else:batch(task)
