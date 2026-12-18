#!/usr/bin/env python3
"""Replay the research certificates, standard library only, Python 3.11+.
Default: all offline checks. The large upstream inventory replay has a separate
entry point, code/audit.py. See README.md for the certificate conventions.
"""
from pathlib import Path
import os,sys,json,gzip,time,math,itertools,argparse
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT/'code'))
from verify import require,unpack,verify,read,one_point,geom,distance
from encode import vector
import boxcheck,rank,interval_check,fullcheck,vcheck,hipcheck
from batch import MMI,E22,E23,U6

C=Path('certificates')
R=Path('records')

def record(tag):
    return json.loads((R/(tag+'.json')).read_text())
def show(*a):
    print(*a,flush=True)

def ambient(c):
    """All ambient pairs with exact unit expansions packed into Python integers."""
    _,L,D=unpack(c['vector'],c['k'])
    def bits(x,S):
        t=r=0
        for i,(_,a) in zip(x,S,strict=True):
            r|=((1<<i)-1)<<t
            t+=a
        return r
    A=[(bits(x,L),bits(y,D)) for x,y in c['table']]
    for (x,y),(u,v) in itertools.combinations(A,2):
        if (y^v).bit_count()>(x^u).bit_count():raise ValueError('ambient pair')
    return len(A)*(len(A)-1)//2

def positive(file,v,k,mode,pairs=False):
    z=read(C/(file+'.json.gz'))
    result=verify(z,expected=(v,k,mode,False))
    if pairs:result['pairs']=ambient(z)
    show(file,result)
    return result

def controls():
    store={q['name']:q for q in record('controls')}
    require(record('hip')['U6']==U6,'U6 mismatch')
    for tag,v,k,mode in [('mmi',MMI,1,'full'),('e22',E22,1,'full'),
                         ('e22grid',E22,1,'grid'),('e23x2',E23,2,'full'),('u6x2',U6,2,'real')]:
        result=positive(tag,v,k,mode,True)
        require(result==store[tag]['check'],'control statistics')
    for tag,v,red in [('e22red',E22,True),('e23',E23,False),('u6local',U6,False)]:
        z=store[tag]
        require(z['vector']==v and z['local'],'local data')
        _,L,D,_,legal=geom(v,1,'real')
        for x in z['local']:
            require(legal(x) and one_point(v,x,reduced=red) is None,'obstruction '+tag)
        show(tag,len(z['local']),'one-point obstructions')
    require(all(a==1 for S,a in unpack(U6)[1]),'U6 uniform inputs')
    return

def eight():
    import wcheck,emit_bounds,t8_cnf,star_check,star_sums,oa_check,pin_check
    require(emit_bounds.load()==star_sums.certificate(),'arithmetic proof')
    star_check.run()
    oa_check.verify(C/'T8_OA.json.gz')
    pin_check.verify(C/'T8_pins.json.gz')
    import anchor_check
    anchor_check.verify(C/'T8_anchors.json.gz')
    import block_lift,oa_scale
    block_lift.lower()
    for d in (4,7,9):
        block_lift.verify(d)
    g = oa_scale.maps()
    for m,z in ((2,1),(3,1),(3,2),(7,4)):
        require(oa_scale.verify(oa_scale.build(g,m,z),m,z),'interval counts')
    t8_cnf.run()
    require(wcheck.run('T8') == 254, 'T8 rank')
    require(wcheck.run('W8') == 251, 'W8 tight subspace')
    root = json.loads((C/'T8_tight.json').read_text())
    require(math.gcd(*root['q']) == 1, 'primitive coefficients')
    star = dict(vertices=10, edges=[[i,9,1] for i in (0,1,2,4)])
    e = rank.flowcut(star,8)
    require(sum(a*b for a,b in zip(e, root['q'], strict=True)) == 4, 'strict star')
    show('The separate verify_t8.py computes the signed minor over the integers.')

def facets():
    H=record('hip')
    v=vector(7,(R/'F7.txt').read_text().strip())
    require(v==H['F7'],'different F7 normal')
    for tag in ['F7','V7',"V7'"]:
        n,L,D=unpack(H[tag])
        for i,j in itertools.combinations(range(n+1),2):
            bell=lambda side:sum(a for X,a in side if (i in X)^(j in X))
            require(bell(L)==bell(D),'Bell value')
    show('F7 interval',interval_check.run(v))
    s=positive('F7_real',v,1,'real',True)
    require(s['pairs']==61001535,'wrong F7 domain')
    show('F7 full',fullcheck.fullcheck(C/'F7_full.u64.gz',v))
    boxcheck.check(v,'half')
    for j in [1,2]:
        name='F7_tight_'+str(j)
        g=json.loads((C/(name+'.json')).read_bytes())
        require(g['parties']==7 and len(g['graphs'])==126,'F7 graph count')
        z=rank.check(g['graphs'],7,v)
        require(z==record('F7_entropy_'+str(j)),'F7 saved entropies')
        show(name,'tight rank 126')
    for t in ('V7','V7p'):
        hipcheck.check(H,t)
        v=hipcheck.vector(H,t)
        z,s=vcheck.check_rank(H,t)
        require(s['omit']==[126,126] and z==record(t+'_entropy'),'V saved entropies and minor')
        boxcheck.check(v,'half',C/(t+'half.bits.gz'))

def examples():
    require(hipcheck.run()==record('hipcheck'),'example statistics')
    for j,line in enumerate((R/'ju.txt').read_text().splitlines(),25):
        v=vector(7,line)
        n,L,D=unpack(v)
        bell=lambda side,i,j:sum(a for X,a in side if (i in X)^(j in X))
        allb=sorted(bell(L,i,h)-bell(D,i,h) for i,h in itertools.combinations(range(8),2))
        require(allb==[0]*27+[2],'Bell values on Ju-Czech')
        prefix='ju'+str(j)
        if j in (26,27,30):
            boxcheck.check(v,'equal',C/(prefix+'_equal.bits.gz'))
        else:positive('greedy_'+prefix+'_equal',v,1,'equal')
    require(j==31,'number of examples')

def five():
    import five_proof,five_cells
    Path('tmp').mkdir(exist_ok=True)
    f='tmp/five_cells.txt'
    five_proof.run(f)
    t=five_cells.run(f)
    show('Five-party Hilbert check',t)

def projections():
    import projcheck
    require(projcheck.run()=={1:(2765120,22468032),2:(1969088,12925027)},
            'restriction totals')

def sample():
    a=record('first')
    require(len(a)==len({z['row'] for z in a})==24,'batch size')
    require(all(z['n']==6 and z['scale']>1 for z in a),'scope')
    require([z['row'] for z in a]==[11353,88138,88139,43230,23390,1291,80882,11706,12273,
        67989,14237,20833,17750,11351,80904,80908,87665,80862,43045,57493,57495,77504,80888,3135],'batch IDs')
    for r in a:
        positive('n6_'+str(r['row'])+'_unit',r['vector'],1,'unit')

def six():
    import checksix
    z=checksix.main()
    require({str(i):t for i,t in z.items()}==record('checksix'),'six-party results')
    show('The 44 replacement tables were checked directly. To recompute the upstream seed maps see code/audit.py.')

if __name__=='__main__':
    checks={f.__name__:f for f in [eight,controls,facets,examples,sample,six,five,projections]}
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('steps',nargs='*',help='Any of '+', '.join(checks))
    args=p.parse_args()
    require(__debug__,'Do not use python -O.')
    start=time.monotonic()
    for s in args.steps or list(checks):
        if s not in checks:p.error('unknown step '+s)
        show('\nChecking',s)
        checks[s]()
        show('Passed',s,'elapsed',round(time.monotonic()-start,2),'seconds')
    show('All selected checks passed.')
