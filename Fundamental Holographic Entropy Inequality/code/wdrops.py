from wrank import *
from support import trees
from treecuts import witness
from projgraph import find
from labels import size
from itertools import combinations

def test(p,drop,how='trees',ev=1):
    h,_,a=indices(8,drop)
    q=np.array(project(p.q.tolist(),drop))
    if not q.any() or not len(p.N):return
    N=ll(p.N)
    V=np.array([project(up(d).tolist(),drop) for d in N])
    if not V.any():return
    if how=='trees':
        A,f=trees(q.tolist())
        g=A@V.T
        for j in pick(g):
            p.include(embed(f(j),8,drop))
        print(drop,len(A),'rank',len(p.R),p.time(),flush=True)
        return
    for i,d in enumerate(V):
        if not d.any() or (np.array(p.R)@up(N[i])).any():continue
        for s in [-1,1]:
            k=max(1,max(abs(d)))
            for at in range(3):
                v=(k*q+s*d).tolist()
                v=[t//math.gcd(*v) for t in v]
                t=fast(v,cap=3000)
                if t[0] is False:
                    f,e=witness(v,t)
                    g=graph(h,f)
                elif not t[0] or how=='fast':break
                else:
                    w=find(v,cap=3000,limit=0.6)
                    if not w:break
                    g,e,_=w
                if np.dot(e,q):
                    k=math.ceil(-s*(e@d)/(e@q))
                    continue
                assert np.dot(e,d)
                p.include(embed(clean(g,h),8,drop))
                break
    print(drop,'rank',len(p.R),p.time(),flush=True)

def go(t='V7p_star0:2',name='wd',steps=2,projs=1,skip=0,step=1):
    p=Manager(t)
    p.file=Path('tmp/work_'+name+'_'+p.name+'.jsonl')
    if p.file.exists():
        for l in p.file.read_text().splitlines():p.include(json.loads(l),False)
    for how in (['trees','fast']+['proj']*projs):
        for k in range(1,steps+1):
            for i,drop in enumerate(combinations(range(9),k)):
                if 7 in drop or (how=='proj' and i%step!=skip):continue
                test(p,drop,how)
        p.show()
    p.finish()
if __name__=='__main__':go(*sys.argv[1:3],*map(int,sys.argv[3:]))
