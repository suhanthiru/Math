"""Compute all alternating-arm maps, verify their signs and compare small sets."""
from run import *
from peel import larger,report,small
from differential import by_code
from collections import Counter
from maps import graph6,audit

def make():
    subprocess.run(['rustc','--edition','2021','--cfg','arm_mode','-O',
                    str(ROOT/'src'/'arms.rs'),'-o',exe('arms')],check=True)

def arm_chunk(args):
    raw,opts=args
    p=subprocess.run([exe('arms')]+opts,input=raw,capture_output=True,check=True)
    r=list(map(int,p.stderr.split()))
    check(len(r)==5 and r[0]==raw.count(b'\n'))
    check(r[-1]==p.stdout.count(b'\n'))
    return r,p.stdout

def arms(n,jobs,opts=[]):
    path=OUT/f'arms{n}.txt'
    before=time.time()
    stats=[0]*5
    records=[]
    with source(catalog(n)) as stream:
        group=((x,opts) for x in chunks(stream,8192))
        for nums,r in ordered(arm_chunk,group,jobs):
            stats=[a+b for a,b in zip(stats,nums)]
            records.append(r)
    graphs,pairs,nodes,weight,maps=stats
    m=3*n//2
    check(graphs==SIZES[n] and pairs==graphs*(m*(m-1)//2-3*n))
    if opts:
        check(sorted(path.read_bytes().splitlines())==sorted(b''.join(records).splitlines()))
    else:
        path.write_bytes(b''.join(records))
    records=path.read_bytes().splitlines()
    check(len(set(records))==len(records)==maps)
    counts=Counter()
    for c,p,r in larger(n):
        a=audit(r)
        check(a['weak'] and a['genus']==1)
        counts[(c,*p)]+=1
    tag='arms' if not opts else 'armcheck'
    msg=dict(n=n,graphs=graphs,pairs=pairs,nodes=nodes,space=weight,maps=maps,positive=len(counts))
    if n<=20:
        expected={(c,*p):r for c,p,r in small() if len(r)==n+1}
        check(expected=={(c,*p):r for c,p,r in larger(n)})
    if n in (22,24,26) and (OUT/f'outer{n}.log').exists():
        direct={}
        for line in (OUT/f'outer{n}.log').read_text().splitlines():
            if line.startswith('#'):continue
            a=re.fullmatch(r'\d+ (\S+) \[(\d+), (\d+)\] order=0 g=1 contacts=\[(\d+), (\d+), (\d+)\].*',line)
            check(a)
            direct[(a[1],int(a[2]),int(a[3]))]=sum(map(int,a.groups()[3:]))
        check(counts==direct)
    (OUT/f'{tag}{n}.json').write_text(json.dumps(msg,indent=1)+'\n')
    print(tag,msg,'seconds',round(time.time()-before,2),flush=True)
    if not opts:
        report(larger(n),n)

def direct(n):
    raw=subprocess.check_output([exe('rotation'),'arm'],input=catalog(n).read_bytes())
    (OUT/f'outer{n}.log').write_bytes(raw)
    print('all three arm orders',n,raw.splitlines()[-3:],flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('orders',type=int,nargs='*')
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--direct',action='store_true')
    parser.add_argument('--no-force',action='store_true')
    parser.add_argument('-j',type=int,default=4)
    args=parser.parse_args()
    if args.build:
        make()
    for n in args.orders or [10,18,20,22,24,26]:
        if args.direct and n in (22,24,26):
            direct(n)
        arms(n,args.j,['--no-force'] if args.no_force else [])
