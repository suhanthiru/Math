from fivecone import *
def small(h):
    # integer loopless multigraph with nonincreasing even degree sequence
    # at most 2h per vertex, no edge exceeds half either degree.
    G=np.zeros((6,6),np.int16)
    perms=np.array(list(it.permutations(range(6))),np.int32)
    edge=np.zeros((6,6),int)
    for i,(a,b) in enumerate(E):edge[a,b]=edge[b,a]=i
    PP=edge[perms[:,np.array(E)[:,0]],perms[:,np.array(E)[:,1]]]
    for D in it.combinations_with_replacement(range(h,-1,-1),6):
        if D[0]==0 or sum(D)<3*h:continue
        d=np.array(D)
        lookup=PP[(d[perms]==d).all(1)]
        def visit(u):
            if u==6:
                z=G[tuple(np.array(E).T)]
                if len(lookup)>1:
                    if np.min(z[lookup[:,0]])<z[0]:return
                    k=z[lookup]
                    # lexicographically first
                    for i,b in enumerate(z):
                        if (k[:,i]<b).any():return
                        k=k[k[:,i]==b]
                        if len(k)==1:break
                yield list(map(int,z))+[h]
                return
            need=2*D[u]-sum(G[:u,u])
            if need<0:return
            R=[min(D[v],2*D[v]-sum(G[:u,v])) for v in range(u+1,6)]
            if need>sum(R) or any(v<0 for v in R):return
            for a in it.product(*(range(v+1) for v in R)):
                if sum(a)==need:
                    G[u,u+1:]=a
                    yield from visit(u+1)
        yield from visit(0)
def run(h):
    t=time.monotonic()
    f=np.load('tmp/hec5.npz')
    B=f['B'];H=f['H'];M=f['M'];D=f['D'];G=f['G']
    old=[];nb=0;good=0;extra=[];count=Counter()
    for b in small(h):
        nb+=1
        L=H@b
        if L.min()<0:continue
        good+=1
        if h>=2:
            y=np.flatnonzero((B[:,:-1]<=b[:-1]).all(1)&(B[:,-1]<h))
            if len(y) and ((M[:,y]*G[:,None])<=L[:,None]).all(0).any():continue
        q=np.array(b)@D
        assert not (q%2).any()
        q=(q//2).tolist()
        count[sum(b[:-1])]+=1
        if not np.any((B==b).all(1)):
            extra.append(b)
            if len(extra)<14:print('hole',b,fmt(q),flush=True)
    np.save(f'tmp/holes_{h}.npy',np.array(extra,np.int32))
    print(h,'tested',nb,'good',good,'no peel',sum(count.values()),count,'extras',len(extra),'s',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    for k in map(int,sys.argv[1:]):run(k)
