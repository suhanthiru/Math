"""Exact permutation contractions for the restriction to spectator derivatives."""
from jet_words5 import *
taus=sw[3,4]
KQ=np.arange(120,dtype='i4')
@cache
def data(k,letter=''):
    if letter:
        d=np.load(tmp/('spec%d%s.npz'%(k,letter)))
        return d['orbit'],d['table']
    if k==1:
        def count(p):
            a=set(range(5));c=0
            while a:
                c+=1;i=a.pop()
                while p[i] in a:i=p[i];a.remove(i)
            return c
        return KQ,np.array([[2**count(p)] for p in P],'i8')
    d=np.load(tmp/('active%d.npz'%k))
    return d['orbit'],d['table']
def rel(W):
    return m[inv[W[:,-1:]],W[:,:-1]]
def active_eval(W,letter,table=None):
    # W includes Q. Apply qubit spin transpose at position 4.
    k=W.shape[1]-1
    O,T=data(k)
    if table is not None:T=table
    D=np.zeros((len(W),T.shape[1]),dtype='i8')
    F=fix[W];used=(W!=F)
    for mask in product([0,1],repeat=k+1):
        h=np.array(mask,bool)
        g=np.flatnonzero(used[:,h].all(1)) if any(mask) else np.arange(len(W))
        if not len(g):continue
        v=F[g]
        v[:,h]=W[g][:,h]
        if letter=='A':v=m[inv[v],taus]
        i=O[wordid(rel(v))]
        if sum(mask)%2:D[g]-=T[i]
        else:D[g]+=T[i]
    return D
def spect_eval(W,letter):
    k=W.shape[1]
    O,T=data(k,letter)
    return T[O[wordid(W)]]
def arity(k,letter,phys):
    return data(k,letter if phys else '')[1].shape[1]
@cache
def localset(mode,qubit=False):
    if mode=='g' and qubit:return KQ
    j=4 if mode=='b' else 3
    return np.flatnonzero(perm[:,j]==j).astype('i4')
@cache
def index_map(mode,qubit=False):
    a=localset(mode,qubit)
    z=np.full(120,-1,'i4');z[a]=np.arange(len(a))
    return z
def combid(a):
    ids=np.zeros(len(a),dtype='i4')
    for j,v in enumerate(np.sort(a,axis=1).T):
        ids+=np.array([comb(int(i)+j,j+1) for i in range(24)],'i4')[v]
    return ids
def keyid(W,mode,active):
    if active:
        p=combid(index_map(mode)[W[:,:-1]])
        return len(localset(mode,True))*p+index_map(mode,True)[W[:,-1]]
    return combid(index_map(mode)[W])
@cache
def loworbs(k,mode,active):
    # Simultaneous left and right permutations of the three unmarked a slots.
    ww=localset(mode)
    p=np.array(list(combinations_with_replacement(ww,k)),'i4')
    p=p[np.argsort(combid(index_map(mode)[p]))]
    q=localset(mode,True) if active else np.array([0],'i4')
    N=len(p)*len(q)
    canon=np.arange(N,dtype='i4').reshape(len(p),len(q))
    for l in sub[3]:
        for u in sub[3]:
            v=m[l,m[p,u]]
            h=combid(index_map(mode)[v])
            x=index_map(mode,True)[m[l,m[q,u]]] if active else np.array([0],'i4')
            np.minimum(canon,h[:,None]*len(q)+x,out=canon)
    ids,O=np.unique(canon.ravel(),return_inverse=True)
    W=p[ids//len(q)]
    if active:W=np.column_stack((W,q[ids%len(q)]))
    assert np.array_equal(O[keyid(W,mode,active)],np.arange(len(W)))
    return W,O
def crows(W,mode,letter,active,reverse):
    n=len(W);k=W.shape[1]-int(active)
    evalword=active_eval if active else spect_eval
    if mode=='g':
        assert letter=='A'
        def val(A):return evalword(inv[A] if reverse else A,letter)
        if not active:return val(W)
        # Twice the trace-free qubit contraction for the omitted slot 3.
        q=W[:,-1]
        v=perm[q,3]
        H=2*val(W)
        sel=v==3
        H[sel]=0
        A=W[~sel].copy()
        A[:,-1]=m[sw[v[~sel],3],q[~sel]]
        H[~sel]-=val(A)
        return H
    Y=np.zeros((n,arity(k,letter,not active)),dtype='i8')
    for mask in product([0,1],repeat=k):
        A=m[W,np.array([taus*t for t in mask]+([taus] if active else []))]
        T=evalword(inv[A] if reverse else A,letter)
        Y+=(-1)**sum(mask)*2**(k-sum(mask))*T
    return Y
def build_piece(k,mode,letter,active,reverse,batch=1100):
    W,O=loworbs(k,mode,active)
    return np.vstack([crows(W[j:j+batch],mode,letter,active,reverse) for j in range(0,len(W),batch)])
def used_rev(mode,letter):
    if mode=='g':return [0,1] if letter=='A' else []
    return [int(mode.upper()!=letter)]
def brief(k=2):
    t=perf_counter()
    for mode in ('a','b','g'):
        for letter in 'BA':
            if mode=='g' and letter=='B':continue
            for reverse in [0,1]:
                V=build_piece(k,mode,letter,True,reverse)
                U=build_piece(4-k,mode,letter,False,reverse)
                if reverse not in used_rev(mode,letter):
                    assert not V.any(),(k,mode,letter,reverse,abs(V).max())
                print('core',k,mode,letter,reverse,V.shape,len(independent(V)),abs(V).max(),'spec',U.shape,len(independent(U)),abs(U).max(),'seconds',perf_counter()-t,flush=True)
                np.savez(tmp/('piece%d%s%s%d.npz'%(k,mode,letter,reverse)),act=V,spec=U)
if __name__=='__main__':
    for k in [2,3]:brief(k)
