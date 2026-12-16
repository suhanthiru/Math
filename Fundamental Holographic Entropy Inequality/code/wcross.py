from wstrong import *
from facewalk import Explore

def shared(p,verbose=True):
    V=p.V.copy();S=[];G=[]
    for f in sorted(Path('tmp').glob('htree_*.json')):
        z=json.loads(f.read_text())
        S.extend(z['values']);G.extend(z['graphs'])
    for f in sorted(Path('tmp').glob('work_*_V7p*.jsonl')):
        for line in f.read_text().splitlines():
            g=json.loads(line)
            G.append(g);S.append(flowcut(g,8))
    E=np.array(S,dtype=np.int64)
    good=E@p.q==0;test=E@p.V.T
    hit=np.flatnonzero(good&test.any(1))
    if not len(hit):return
    chosen=hit[pick(test[hit])]
    for j in chosen:p.include(clean(G[j],8))
    if verbose:print('shared rank',126+len(p.G),p.time(),flush=True)

def run(t,limit=90):
    name=t.replace(':','_')
    if not Path('tmp/htree_'+name+'.json').exists():
        try:z=score(t,store=True)
        except Exception as e:print('skip',e);return
        if not z:return
    p=get(t,'wc',['wj','sw','wl','wvar'])
    if not len(p.N):p.finish();return
    shared(p)
    if p.N.size and limit:
        b=prepare(p)
        F=b.init()
        if len(p.N):b.even(*F,limit=16000)
        if len(p.N):
            roots=[clean(g,8) for g in p.G[::-1]+p.prior[::-1]]
            e=Explore(p,b)
            e.run(roots,limit)
    p.show();p.finish()
if __name__=='__main__':
    for t in sys.argv[1:]:
        try:run(t,85)
        except Exception as e:
            import traceback
            traceback.print_exc()
