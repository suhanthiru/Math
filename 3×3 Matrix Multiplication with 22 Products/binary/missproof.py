"""Audit or repeat the exact missing-center restoration for five plane types.
Use planesproof.py and groupcheck.py to regenerate the inputs from the table.
"""
from pathlib import Path
import tempfile,hashlib,json,subprocess,argparse,os
from groupcheck import key,table,read
from sixcert import digest
D=Path(__file__).resolve().parent
P=D/'proofs'/'miss.json'
N={414:43,416:282,427:55,428:197,432:924}
def compile_run(d,name,*args):
    exe=d/(name+('.exe'if os.name=='nt'else''))
    subprocess.run(['rustc','-Awarnings','--edition=2021','-O','-C','target-cpu=native',str(D/(name+'.rs')),'-o',str(exe)],cwd=d,check=True)
    u=subprocess.check_output([str(exe),*map(str,args)],cwd=d,text=True)
    assert 'HIT'not in u
    print(u,flush=True)
    return u
def source(i):
    stem='grp428all'if i==428 else 'full'+str(i)
    rec=json.loads((D/'proofs'/f'flat{i}.json').read_text())
    name=stem+'.bin'
    sha=rec['data'][name]if i==428 else rec['projected_sha256']
    assert digest(D/name)==sha
    return D/stem,sha
def orbits(i,x,f):
    raw={key(s)for s in read(x.with_suffix('.bin'))}
    count=len(raw);n=0
    for s in read(f):
        k=key(s)
        assert k in raw
        n+=1
        for l,r in table():raw.discard(key(s,l,r))
    assert not raw and n==N[i]
    return count
def audit(d,i,cross):
    x,h=source(i);f=d/f'miss{i}.bin'
    assert f.stat().st_size==102*N[i]
    if cross:print(i,'raw grouped',orbits(i,x,f),flush=True)
    lines=(d/f'miss{i}.work').read_text(encoding='ascii').splitlines()
    rec=[list(map(int,z.split()))for z in lines]
    assert len(rec)==(N[i]+127)//128
    prev=[0]*10
    for j,v in enumerate(rec):
        assert len(v)==len(prev) and all(a<=b for a,b in zip(prev,v))
        n,g,first,roots,second,third,total,ok,tries,adm=v
        assert n==min(128*(j+1),N[i]) and first==42*g and third==144*second
        assert total>=ok and tries>=adm
        prev=v
    print(i,rec[-1],flush=True)
    return dict(source=h,reps=digest(f),counts=rec)
def main():
    if not __debug__:raise RuntimeError('enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--collect',action='store_true');g.add_argument('--replay',action='store_true')
    p.add_argument('--cross',action='store_true',help='check every GL(3,2) orbit independently in Python')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='misscheck_',dir=D)as tmp:
        d=Path(tmp)if a.replay else D
        if a.replay:
            compile_run(d,'grpmin',*(x for i in N for x in [source(i)[0],f'miss{i}.bin']))
            output=compile_run(d,'missplane',*N)
            assert [int(l.split()[0])for l in output.splitlines()]==list(N)
        r={str(i):audit(d,i,a.cross)for i in N}
        if a.collect:P.write_text(json.dumps(r,indent=1)+'\n',encoding='ascii')
        assert r==json.loads(P.read_text())
    print('Replay passed' if a.replay else 'Archived counts match')
if __name__=='__main__':main()
