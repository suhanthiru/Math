"""Independent checks of the checker. No random trial is used in the theorem."""
from pathlib import Path
import argparse, gzip, json, random, subprocess, sys, tempfile
from itertools import permutations
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import pure as V

def must(cond,reason):
    if not cond:
        raise RuntimeError(reason)

def comparisons(n,seed):
    rng=random.Random(seed)
    # A low binary part makes every subset sum distinct. Rows include
    # an all-zero coarse row, a tied row and rows with large central values.
    coarse=[[0]*10,[3]*10,[rng.getrandbits(180) for _ in range(10)],[rng.randrange(7) for _ in range(10)]]
    vals=[]
    for a in coarse:
        p=list(range(10));rng.shuffle(p)
        vals.append([(v<<10)+(1<<p[j]) for j,v in enumerate(a)])
    totals=[[sum(r[j] for j in range(10) if m&(1<<j)) for m in range(1024)] for r in vals]
    for t in totals:must(len(set(t))==1024,'subset tie')
    priority=list(permutations(range(4)))
    def lit(z,order):
        if z<0:return not lit(-z,order)
        if z==1:return True
        if z<=25:return order==z-2
        q,b=divmod(z,1024);i,a=divmod(q,1024)
        return totals[i-1][a]>totals[i-1][b]
    for j in range(4):
        for a in range(1024):
            for g in range(10):
                b=a^(1<<g)
                must(lit(V.gt(j,a,b),0)==(totals[j][a]>totals[j][b]),'single-bit comparison')
    for _ in range(n):
        a,b=rng.sample(range(1024),2)
        i=rng.randrange(4)
        must(lit(V.gt(i,a,b),0)==(totals[i][a]>totals[i][b]),'comparison')
    print('Signed comparisons agree with direct sums on',40960+n,'comparisons including overlapping sets.')
    count=0
    for code in sorted(V.cases):
        x,_=V.state(code,rng.randrange(5),7)
        for rep in range(n//87+1):
            owner=[0,1,2,3]+[rng.randrange(4+(rep%2)) for _ in range(6)]
            if rep%13==4:
                owner=[rng.randrange(4)]+[4]*9
            rng.shuffle(owner)
            y=[sum(1<<g for g in range(10) if owner[g]==i) for i in range(4)]
            if x==y:continue
            changed=[i for i in range(4) if x[i]!=y[i]]
            base=''.join(map(str,owner))
            order=rng.randrange(24)
            for mask in (0,sum(1<<i for i in changed),sum(1<<i for i in changed if rng.randrange(2))):
                s=base+(format(mask,'x') if mask else '')
                for rule in (2,7):
                    if owner.count(4)==9 and rule==2:continue
                    gate=0 if rule==2 or 4 not in owner or (rep%3==2 and owner.count(4)!=9) else rng.randrange(2,26)
                    c=V.menu(x,rule,s,gate)
                    for which in {order,gate-2 if gate else order}:
                        got=c is None or any(lit(z,which) for z in c)
                        lost=[i for i in changed if totals[i][y[i]]<totals[i][x[i]]]
                        fail=False
                        if 4 in owner:
                            if gate==0:fail=bool(lost)
                            else:
                                first=next(i for i in priority[which] if i in changed)
                                fail=which+2!=gate or first in lost
                        for i in range(4):
                            proj=(mask>>i)&1
                            fail |= proj and i in lost
                            floor=totals[i][x[i] if proj else y[i]]
                            # Directly sum physical goods after deleting one.
                            for g,j in enumerate(owner):
                                if j!=4 and i!=j:
                                    fail |= sum(vals[i][h] for h,t in enumerate(owner) if h!=g and t==j)>floor
                        must(got==bool(fail),(code,x,y,s,gate,which))
                        count+=1
    print('Competitor semantics agree in',count,'tests across all 87 patterns.')

def rejected(f):
    try:
        f()
    except (ValueError,TypeError,IndexError):
        return True
    return False

def mutations(path,exe):
    file=min(path.glob('T*.gz'),key=lambda p:p.stat().st_size)
    doc=json.loads(gzip.decompress(file.read_bytes()))
    V.leaf(doc)
    m=doc['case']
    x,_=V.state(m,doc['order'],doc['rule'])
    original=''.join(next((str(i) for i in range(4) if x[i]&(1<<g)),'4') for g in range(10))
    z=V.gt(0,8,1)
    bad=[
        ('wrong case',{**doc,'case':'T2222s1111'}),
        ('uncovered priority',{**doc,'rule':1}),
        ('no conclusion',{**doc,'lines':doc['lines'][:-1]}),
        ('missing hints',{**doc,'lines':doc['lines'][:-1]+[['R',[],[]]]}),
        ('forward hint',{**doc,'lines':doc['lines'][:-1]+[['R',[],[len(doc['lines'])]]]}),
        ('invented assumption', ['F',[9000001]]),
        ('reflexive bid',['M',original,2 if doc['rule']==7 else 0]),
        ('missing agent',['M','0000111112',0]),
        ('empty competitor',['M','4444444444',2]),
        ('invalid order gate',['M','4444444441',26]),
        ('invented tree axiom',['F',[V.gt(0,x[0],x[1]),V.gt(1,x[1],x[0])]]),
        ('forged floor',['M',original[:-1]+'02',0]),
        ('negative coefficient',['A',[z,-z],[-1,-1]]),
        ('one negative coordinate',['A',[z],[1]]),
        ('malformed arithmetic name',['A',[27],[1]]),
        ('empty combination',['A',[]]),
        ('non-unit proof',['R',[],[0]]),
    ]
    # Insert malformed records before a completely valid refutation. Shift
    # every original reference to preserve the proof behind the bad step.
    shifted=[[r[0],r[1],[k+1 for k in r[2]]] if r[0]=='R' else r for r in doc['lines']]
    def prefix(line):
        return {**doc,'lines':[line]+shifted}
    # Use an admissible but unused arithmetic clause as the positive control.
    good=prefix(['A',[z,V.gt(0,1,2),V.gt(0,2,8)]])
    V.leaf(good)
    scratch=HERE/'local';scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch,prefix='reject-') as tmp:
        def lean(data,extra=(),dup=False):
            if exe is None:return None
            p=Path(tmp)/'sample.json'
            p.write_text(json.dumps(data))
            r=subprocess.run([str(exe),*extra,str(p)]+([str(p)] if dup else []),
                             text=True,capture_output=True)
            return r.returncode==0
        if exe:
            must(lean(doc),'Lean pilot')
            must(lean(good),'Lean positive control')
            must(not lean(doc,('--all',)),'Lean incomplete inventory')
            must(not lean(doc,dup=True),'Lean duplicate inventory')
        for reason,data in bad:
            if type(data) is list:
                data=prefix(data)
            must(rejected(lambda:V.leaf(data)),('accepted Python',reason))
            if exe:must(not lean(data),('accepted Lean',reason))
        for lst in ([str(file)],[str(file),str(file)]):
            p=subprocess.run([sys.executable,'-I','-S',str(HERE/'pure.py'),*lst],capture_output=True)
            must(p.returncode!=0,'inventory omission or duplicate')
    print('Rejected',len(bad),'invalid proof inputs, one incomplete inventory and one duplicate',
          'in both checkers.' if exe else 'in Python.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--exe',type=Path,help='Also run rejection tests against the Lean binary.')
    p.add_argument('--directory',type=Path,default=HERE/'certified')
    p.add_argument('--seed',type=int,default=137)
    p.add_argument('--samples',type=int,default=8700)
    opts=p.parse_args()
    comparisons(opts.samples,opts.seed)
    mutations(opts.directory,opts.exe.resolve() if opts.exe else None)
