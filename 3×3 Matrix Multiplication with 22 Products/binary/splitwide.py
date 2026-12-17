"""How much room does a paired space have for extra low products?"""
from splitline import *
from itertools import combinations
import sys
@cache
def families(s):
    pts=[(u,b) for u,w in enumerate(graph(s),1)for b in w]
    ans=defaultdict(int)
    for k in range(4):
        for g in combinations(pts,len(s)+k):
            ps=tuple(xx(u,b)for u,b in g)
            if len(basis(ps))!=len(s):continue
            r=0
            if k:
                for i,a in enumerate(span(ps)):
                    if a==0:r|=i
            h=rref(g[i][1]for i in bits(r))
            ans[(k,h)]+=1
    return tuple(sorted(ans.items()))
def classify(cases):
    total=Counter();hist=Counter();upper=Counter()
    n=Counter();qs=Counter()
    for i,(d,e,z,w,l)in enumerate(cases):
        sets=Counter([(0,())])
        n[2+sum(sum(len(x)for x in graph(s))for v,s in l)]+=1
        for v,s in l:
            g=Counter()
            for (k,h),t in families(s):
                for (b,f),j in sets.items():
                    if k+b<=3:g[(k+b,rref(h+f))]+=t*j
            sets=g
        for (k,h),a in sets.items():
            hist[k,len(h)]+=a
            if len(h)>=k+2:
                total[k,len(h)]+=1
                upper[k]+=a
                qs[k,i]+=1
    print('points',n,flush=True)
    print('all',hist,flush=True)
    print('keep',total,upper,flush=True)
    print('cases',Counter(k for k,i in qs),flush=True)
if __name__=='__main__':
    details={}
    cases=generate(details,9)
    print(details,flush=True)
    Path('splitwide.json').write_text(json.dumps(cases),encoding='ascii')
    classify(cases)

