"""Examine the near-extremal measures from discovery only."""
from eight_price import *
import itertools
def analyze(name,file):
    z=np.load(name+'.npz')
    y=z['y'].copy()
    y/=sum(y);n=len(y)
    h=z['h']
    edges=np.bitwise_count(h)
    can=np.fromfile('../oriented/orientable.bin',dtype='u1')[z['index']]
    log('nonorientable dual',y[can==0].sum(),'nonorientable first support',sum((can==0)&(y>0)),'total',sum(can==0))
    log('density',y@edges/35,'level',z['t'],'support',sum(y>0))
    ids=np.argsort(-y)
    for k in [5,10,20,50,100,200,500,900,1500]:log('top',k,'sum',sum(y[ids[:k]]))
    for i in ids[:12]:log('idx',int(i),'mask',int(h[i]),'y',y[i],'edges',int(edges[i]),'orient',can[i])
    log('edge count distribution',np.round(np.bincount(edges,weights=y),7))
    u,v=rows(file)
    k=sum(y>0)
    g=v[v.max(axis=1)<k]
    V=projection(g,k)
    # Dense-region faces often have enough extensions but no exact
    # extension distribution matching the full dual. Quantify that by LP.
    for med in [1,10,100]:
        goal=y[:k]
        A=sparse.hstack([V.T,sparse.eye(k)])
        c=np.r_[np.zeros(len(g)),np.minimum(med,1/np.sqrt(goal))]
        o=linprog(c,A_eq=A,b_eq=goal,method='highs')
        assert o.success
        mass=o.x[:len(g)]
        missing=o.x[len(g):]
        log('extension max weight',med,'cost',o.fun,'unresolved mass',missing.sum(),'support',sum(mass>1.e-9))
        for i in np.argsort(-missing)[:5]:
            log('lost',int(i),int(h[i]),'edges',edges[i],'y',goal[i],'diff',missing[i])
if __name__=='__main__':analyze(*sys.argv[1:])
