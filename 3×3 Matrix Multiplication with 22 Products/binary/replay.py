"""Reproducible binary quotient computations. Use Python 3.10+ without -O.

A default run checks the archived coverage tables, not the UNSAT claims.
--replay regenerates all requested search trees in a local working folder.
A missing block, unclosed cutoff, unexpected model, inconsistent checksum,
unsafe option, or missing input is a failure.
"""
import argparse,ast,hashlib,json,os,re,subprocess,sys,tempfile
from collections import Counter,defaultdict
from pathlib import Path
import transports,uppers
ROOT=Path(__file__).resolve().parent
ARCHIVE=ROOT/'proofs'
# (quotient and prior improvements, number of buckets, tail, filters,
#  block size, cutoff, length, expected canonical, exceptional, feasible)
SEARCH={
 'c410':('410',6,10,90,128,500000,15,264,0,2),
 'c478':('478,210,240,241,363,400,409',107,15,180,128,50000,18,28951,36,32),
 'c481':('481,210,240,241,363,400,409',1863,15,160,1024,10000,19,1767796,9,12),
 'c468':('468,241,400,409',93,16,176,256,4000,19,107209235,1083,0),
 'c467':('467',1,17,160,32,10000,19,4916675,3,0),
 'c477':('477,409',1,17,160,32,30000,19,94133,0,0),
 'c482':('482',6,17,192,16,4000,19,230270,0,1),
 'c483':('483,241,400,409',185,16,160,512,8000,19,2251132,0,34),
}
# The input lifts and all hashes use trace-order triples.
LIFTS={
 'c481':(1,20,1053,5832,2981,8943,8943,'40fc87f3e7dbbca4711ed2a2dc942be5c49c7ae17be64b8f5dd052bd4a3c7ded'),
 'c482':(1,84,162,480,404,1212,1212,'bcf82508287bebd3f0812b67a2397992827467c89bb53b8fad04c0722ae0e74b'),
 'c483':(1,160,316,2761,1295,3885,2058,'486b4e1409b9a44dcd470dbf9c3277de03a3fd39435882c78be913e686ea7414'),
}
# Coverage of the first, fully completed subrange of high8. Every invocation
# of wrun uses the same order from marked.rs, starting at the upper end.
WIDE={'sixplus':('high8',89,97,15,160,512,100000),
      'fiveA':('high8',86,89,15,160,512,100000),
      'fiveB':('five8',78,86,16,288,128,50000)}
SMALL={210:(22425,14894),240:(391,146),241:(761,0),363:(15554,0),400:(400,0),409:(68,0)}
GROUPED={210:(29704067,16574500,1424379,2318861,17000664422294782677),
         240:(27296986,13625688,1133960,1999409,9992423501912768893)}
def lines(p):
    return [l.strip()for l in Path(p).read_text(encoding='utf-8-sig').splitlines()if l.strip()]
def sortkey(l,k=2):return tuple(map(int,l.split(maxsplit=k)[:k]))
def archive_label(key):
    return ARCHIVE/(key+'.json')
def digest(rows):
    return hashlib.sha256(''.join(l+'\n'for l in rows).encode('ascii')).hexdigest()
def write(key,data):
    ARCHIVE.mkdir(exist_ok=True)
    archive_label(key).write_text(json.dumps(data,indent=1)+'\n',encoding='ascii',newline='\n')
def read(key):return json.loads(archive_label(key).read_text())
def getlogs(key,directory):
    wide=key in WIDE
    if wide:
        stem,first,stop,_,_,width,cutoff=WIDE[key]
        wanted=range(first,stop)
    else:
        _,stop,_,_,width,cutoff,*_=SEARCH[key]
        wanted=range(0,stop)
        stem=key
    def records(ext,sort=2):
        data=lines(directory/(stem+'.'+ext))
        if wide:data=[l for l in data if int(l.split()[0])in wanted]
        return sorted(data,key=lambda l:sortkey(l,sort))
    rows=records('work')
    meta=records('meta',1)
    op=records('open',3)
    sat=records('sat',3)
    assert [int(l.split()[0])for l in meta]==list(wanted)
    tree=defaultdict(list)
    for s in rows:tree[int(s.split()[0])].append(s)
    assert set(tree)<=set(wanted)
    tot=Counter()
    report=[]
    for l in meta:
        a=l.split()
        i=int(a[0])
        if wide:
            assert len(a)==10
            h,low,front,n,v,orbit,un,yes=map(int,a[2:])
            assert h==int(a[1],16).bit_count()
        else:
            assert len(a)==11
            _,front,n,start,end,pref,pot,v,orbit=map(int,a[1:-1])
            assert start==0 and end==n
        assert n==(front+width-1)//width
        batch=tree[i]
        assert len(batch)==n
        sums=Counter()
        for j,line in enumerate(batch):
            z=line.split();assert len(z)==(17 if wide else 12)
            assert tuple(map(int,z[:2]))==(i,j)
            f,b,act,valid,orb=map(int,z[2:7])
            assert 0<=valid<=act<=b and valid<=orb
            sums['prefix']+=f;sums['potential']+=b
            sums['profiles']+=valid;sums['orbit']+=orb
            sums['xor']^=int(z[7],16)
            if wide:
                assert sum(map(int,z[8:11]))<=valid
                nodes,u,feasible,y=map(int,z[11:15])
                assert feasible<=u+y
            else:
                nodes,u,y=map(int,z[8:11])
            assert 0<=u+y<=valid if not wide else 0<=u<=valid
            assert (cutoff+1)*u+(valid-u)<=nodes<=(cutoff+1)*valid
            sums['nodes']+=nodes;sums['deferred']+=u;sums['positive']+=y
        assert (sums['profiles'],sums['orbit'])==(v,orbit)
        if wide:assert (sums['deferred'],sums['positive'])==(un,yes)
        else:assert (sums['prefix'],sums['potential'],sums['xor'])==(pref,pot,int(a[-1],16))
        report.append([l,sums['nodes'],sums['deferred'],sums['positive'],digest(batch)])
        tot.update({k:sums[k]for k in ('profiles','orbit','nodes','deferred','positive')})
    assert (len(op),len(sat))==(tot['deferred'],tot['positive'])
    if not wide:
        assert (tot['profiles'],len(op),len(sat))==SEARCH[key][7:]
        for t in sat:
            s=ast.literal_eval(t[t.index('['):]);assert len(s)==SEARCH[key][6]
            uppers.check({int(key[1:]):s})
    else:assert not op and not sat
    data={'batches':report,'totals':dict(tot),'deferred':op,'positive':sat,'work_sha256':digest(rows)}
    if key=='c468':
        assert not lines(directory/'late468.txt')
        closed=lines(directory/'late468.log')
        assert closed[-1]=='total 0' and len(closed)==len(op)+1
        late=[list(map(int,l.split()))for l in closed[:-1]]
        assert [a[:2]for a in late]==sorted([[int(l.split()[0]),int(l.split()[2])]for l in op])
        # allsol counts below the root. The first pass counts the root too.
        assert all(len(a)==8 and 4000<=a[2]<=50000000 and a[3]==0 and a[5:]==[0,0,0]for a in late)
        data['delayed']=[sum(a[2]for a in late),max(a[2]for a in late),digest(closed)]
    if key in ('c410','c478'):
        projected=lines(directory/f'projected{key[1:]}.txt')
        data['projected_sha256']=digest(projected)
        if key=='c410':
            from geo import span,basis
            from upper import pair
            assert len(projected)==2
            for l in projected:
                v=list(map(int,l.split()));assert len(v)==45
                s=list(zip(v[::3],v[1::3],v[2::3]))
                uppers.check({410:s})
                assert all(a%8==0 and not c&73 for a,b,c in s)
                ys=span([pair(a,b) for a,b,c in s])
                assert len(set(ys))==32768
                assert all(len(basis((y>>(9*j))&511 for j in range(3,9)))>=2 for i,y in enumerate(ys) if i.bit_count()>1)
        else:
            assert len(projected)==1793
            rows=lines(directory/'status478.log')
            assert [int(l.split()[0])for l in rows]==list(range(stop))
            extra={int(l.split()[0]):int(l.split()[1])for l in rows}
            assert all(extra[int(l.split()[0])]==3 for l in op)
            data['positions_sha256']=digest(rows)
            data['without_three']=sum(int(l.split()[5])for l in records('work') if extra[int(l.split()[0])]<3)
            assert data['without_three']==21886
            live=[]
            for l in projected:
                v=list(map(int,l.split()));assert len(v)==54
                s=list(zip(v[::3],v[1::3],v[2::3]))
                uppers.check({478:s})
                if sum(4<=x<8 for x in v[::3])<=2:live.append(l)
            assert len(live)==197
            if directory!=ROOT:(directory/'viable478.txt').write_text(''.join(l+'\n' for l in live),encoding='ascii')
            assert lines(directory/'viable478.txt')==live
    if key in LIFTS:
        projected=lines(directory/f'projected{key[1:]}.txt')
        assert len(projected)==LIFTS[key][2]
        data['projected_sha256']=digest(projected)
    return data
def short(d):
    a=lines(d/'shortproof.log')
    report=[]
    for i,(n,j)in SMALL.items():
        line=next(l for l in a if l.startswith(f'result {i} '))
        assert 'open 0 models 0 exhaustive true time 'in line
        v=line.split()
        assert int(v[6])==n
        before=a.index(line)
        assert a[before-1]=='triple cases '+str(int(bool(j)))
        report.append(line.split(' time ')[0])
        if j:
            assert a[before-2]==f'delegate {j} to triple.rs'
            leaf=lines(d/f't{i}.log')[-1].split(' }')[0]+' }'
            nums=tuple(map(int,re.findall(r'\d+',leaf)))
            visits,full,ok,pairs,val=GROUPED[i]
            assert nums==(5408,visits,full,ok,pairs,0,0,val)
            report.append(leaf)
    return report

def shadow(d):
    data=lines(d/'shadow.log')
    assert data[-1]=='total 17448 orbits 97'
    assert ast.literal_eval(data[1][len('canonical '):])==[1,2,13,32,30,11,6,1,1]+[0]*13
    return data
def check479(d):
    import lift3
    expected=lift3.validate479()
    records=lines(d/'raw479.log')
    assert len(records)==11
    leaves=[int(r.split(' leaves ')[1].split()[0])for r in records[:-1]]
    assert leaves==[v for k,v in expected]
    assert sum(leaves)==540
    sol=lines(d/'raw479.txt')
    assert len(sol)==216
    for line in sol:
        t=list(map(int,line.split()))
        assert len(t)==60
        uppers.check({479:list(zip(t[::3],t[1::3],t[2::3]))})
    h=hashlib.sha256((d/'expanded479.bin').read_bytes()).hexdigest()
    assert h=='335cbd864f289135e6a57e447b86366d0aa3302151d420e473af7aa5a3ca8bd9'
    return {'input':digest(lines(ROOT/'input479.json')),'proof':records,
            'projected_sha256':digest(sol),'expanded_sha256':h}
def collect(k,d):
    if k=='c479':return check479(d)
    if k=='small':return short(d)
    if k=='shadow':return shadow(d)
    return getlogs(k,d)
def checkmodel(k,d,record):
    if k not in LIFTS:return
    p=d/f'projected{k[1:]}.txt'
    assert digest(lines(p))==record['projected_sha256']
    a,b,n,*_=LIFTS[k]
    assert len(lines(p))==n
    for row in lines(p):
        v=list(map(int,row.split()));assert len(v)==57
        rec=list(zip(v[::3],v[1::3],v[2::3]))
        uppers.check({int(k[1:]):rec})
def run(key,d,t,compiled):
    def build(file,test=False):
        lab=file+('_test'if test else '')
        if lab in compiled:return compiled[lab]
        exe=d/(lab+('.exe'if os.name=='nt'else ''))
        c=['rustc','--edition','2021','-O','-C','target-cpu=native']
        if test:c+=['--test']
        subprocess.run(c+[str(ROOT/(file+'.rs')),'-o',str(exe)],cwd=d,check=True)
        compiled[lab]=exe
        return exe
    def go(name,args=(),out=None):
        cmd=[str(build(name)),*map(str,args)]
        with (d/(out or name+'.out')).open('wb')as f:
            subprocess.run(cmd,cwd=d,check=True,stdout=f)
    print('Regenerating',key,flush=True)
    if key=='small':
        go('without3',[1000000000,30000000,*SMALL],'shortproof.log')
        for i in GROUPED:go('triple',[i,0,6000,100000],f't{i}.log')
    elif key=='shadow':
        go('shadow',[],'shadow.log')
    elif key=='c479':
        import lift3
        go('rootonly',[479,1000000,ROOT/'ten479.txt','raw479.txt'],'raw479.log')
        go('lift3',[1,10,'raw479.txt','expanded479.bin'],'lift3.log')
        second=d/'other.bin'
        stats,h=lift3.check3(d/'raw479.txt',dump=second)
        assert stats==Counter(quotients=216,rank1=540,rank2=15222,double=270,distinct=270)
        assert second.read_bytes()==(d/'expanded479.bin').read_bytes()
    elif key in SEARCH:
        label,end,tail,filters,width,limit,*_=SEARCH[key]
        # set a deliberately large upper endpoint in the source command
        # so newly discovered buckets would cause an audit failure
        go('campaign',[label,0,1000000,t,tail,filters,width,limit,key])
        projected=f'projected{key[1:]}.txt'
        if key=='c468':
            go('allsol',[label,key+'.open',50000000,'late468.txt'],'late468.log')
        elif key=='c467':
            go('allsol',[label,key+'.open',50000000,projected])
            assert not lines(d/projected)
            assert lines(d/'allsol.out')[-1]=='total 0'
        elif key in ('c410','c478'):
            go('allsol',[label,key+'.sat',50000000,projected])
            if key=='c478':
                import lift5
                go('status478',[],'status478.log')
                assert collect(key,d)==read(key)
                go('lift5',[1,2,projected,'expanded478.bin'],'lift5.log')
                assert lines(d/'lift5.log')[-1]=='totals [1793, 176910, 0, 0, 0] distinct 0 hist {}'
                assert not (d/'expanded478.bin').read_bytes()
                values,_=lift5.check5(d/'viable478.txt')
                assert values==Counter(profiles=197,rank3=19577)
        elif key in LIFTS:
            if key=='c481':
                go('allsol',[label,key+'.open',50000000,'late481.txt'],'late481.log')
                assert lines(d/'late481.log')[-1]=='total 0' and not lines(d/'late481.txt')
            a,b,n,first,second,vis,unique,h=LIFTS[key]
            go('allsol',[label,key+'.sat',2000000,projected])
            assert lines(d/'allsol.out')[-1]=='total '+str(n)
            go('lift4',[a,b,projected])
            line=lines(d/'lift4.out')[-1].split(' }')[0]
            nums=tuple(map(int,re.findall(r'\d+',line)))
            assert len(nums)==6 and (nums[0],nums[1],nums[3],nums[4],nums[5])==(n,first,second,vis,0)
            # Rebuild by a different kernel algorithm and fully verify 729 entries.
            r=subprocess.run([sys.executable,'-B',str(ROOT/'crosslift.py'),projected,str(a),str(b)],cwd=d,check=True,capture_output=True,text=True)
            assert r.stdout.splitlines()[-1]=='sorted list SHA256 '+h
            assert r.stdout.splitlines()[0].endswith('permutation '+str(unique))
            print(r.stdout.strip())
    elif key in WIDE:
        stem,first,stop,tail,filters,width,limit=WIDE[key]
        go('wrun',[first,stop,t,tail,filters,width,limit,stem])
    else:raise ValueError(key)
    actual=collect(key,d)
    assert actual==read(key),key+' differs'
    checkmodel(key,d,actual)
    print('Full replay matched',key,flush=True)
def main():
    if not __debug__:raise RuntimeError('Assertions are required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--replay',action='store_true')
    p.add_argument('--collect',action='store_true')
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('keys',nargs='*')
    a=p.parse_args()
    assert 1<=a.workers<=16
    keys=a.keys or ['small',*SEARCH,'c479','shadow',*WIDE]
    assert set(keys)<={'small','shadow','c479',*SEARCH,*WIDE}
    os.chdir(ROOT)
    transports.audit()
    certs={int(p.stem):json.loads(p.read_text())for p in uppers.DATA.glob('*.json')}
    uppers.check(certs)
    assert all(len(certs[i])==18 for i in (210,240,241,399,403,405))
    for k in keys:
        logs=collect(k,ROOT)
        if a.collect:write(k,logs)
        assert logs==read(k),k
        checkmodel(k,ROOT,logs)
        if k in ('small','shadow','c479'):print(k,'summary matches')
        else:print(k,logs['totals'])
    if a.replay:
        with tempfile.TemporaryDirectory(prefix='recompute_',dir=ROOT) as w:
            d=Path(w);compiled={}
            for k in keys:run(k,d,a.workers,compiled)
        print('Every requested computation reproduced.')
    else:print('Log and input audit only. Use --replay for full recomputation.')
if __name__=='__main__':main()
