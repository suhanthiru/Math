"""Verify the absence of a collision in optimal lists of specified quotients.

The proof includes the input-generation searches, described in projected.md.
This stage hashes their outputs, rechecks the stored count transcripts and
can rerun the grouped criterion and independent hyperplane test.
"""
from pathlib import Path
import sys,hashlib,subprocess,json,tempfile,os,re,argparse
D=Path(__file__).resolve().parent
ALL=[414,416,427,428,432,410,249,481,482,483,248,411,413,87]
FILES=['full414.bin','full416.bin','full427.bin','min428.bin','full432.bin','leafall.bin']+[
        'projected%d.txt'%i for i in (410,249,481,482,483,248,87)]
def digest(p):
    h=hashlib.sha256()
    with p.open('rb')as f:
        while (b:=f.read(1<<20)):h.update(b)
    return h.hexdigest()
def lines(p):return p.read_text(encoding='utf-8-sig').splitlines()
def numbers(s):return list(map(int,re.findall('[0-9]+',s)))
def check(x,y):
    # Grouped and hyperplane tests use different first-factor normalizations.
    assert len(x)==len(ALL)and len(y)==2
    profile={}
    for i,z in zip(ALL,x):
        assert z.startswith(str(i)+' Profile') and z.endswith('count: 0 }')
        j,l,c,b,m,w,h=numbers(z)
        assert j==i and l>0 and b>0 and h==0 and w>=3*m
        profile[str(i)]=dict(lists=l,components=c,bases=b,multiple=m,crossed=w,hits=h)
    hyper={}
    for i,z in zip((411,413),y):
        assert z.startswith(str(i)+' Hist')
        j,n,s,q,c,h,p,t,k,m=numbers(z)
        assert i==j and n==profile[str(i)]['lists']and t==k==0
        assert h==q*255 and s>=n*17 and p<=h and c>=q
        hyper[str(i)]=dict(spaces=n,points=s,qualified=q,crosses=c,planes=h,possible=p,trials=t,hits=k,max=m)
    return dict(grouped=profile,hyperplanes=hyper)
def main():
    if not __debug__:raise RuntimeError('enable assertions')
    p=argparse.ArgumentParser()
    p.add_argument('--replay',action='store_true')
    p.add_argument('--collect',action='store_true')
    args=p.parse_args()
    stored=D/'proofs'/'projectw.json'
    data=check(lines(D/'projectw.log')+lines(D/'proj87.log'),lines(D/'hyperw.log'))
    data['sha256']={x:digest(D/x)for x in FILES}
    if args.collect:stored.write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')
    assert data==json.loads(stored.read_text())
    if args.replay:
        with tempfile.TemporaryDirectory(prefix='projectw_',dir=D)as t:
            t=Path(t)
            def run(stem,*a):
                exe=t/(stem+('.exe'if os.name=='nt'else''))
                subprocess.run(['rustc','-Awarnings','-O','--edition','2021','-C','target-cpu=native',str(D/(stem+'.rs')),'-o',str(exe)],cwd=t,check=True)
                print('Replaying',stem,flush=True)
                return subprocess.check_output([str(exe),*map(str,a)],cwd=D,text=True).splitlines()
            q=run('projectw',t/'groups',*ALL)
            r=run('hyperw',D/'leafall.bin',t/'planes')
            assert check(q,r)=={k:data[k]for k in ['grouped','hyperplanes']}
            for f in FILES:assert digest(D/f)==data['sha256'][f]
    print('Projected W tests passed',sorted(ALL))
if __name__=='__main__':main()

