"""Find a tight star whose weighted majority flips one unobserved coordinate.
At a fixed profile x, connect only neighbors that disagree at a chosen B and
give x one less than all their weights combined. All observed coordinates
must have a nonopposing neighbor. A gap on any unobserved axis is tracked.
"""
from wstrong import *
from functools import reduce
import operator

def stateset(b):
    X=np.array([(a&((1<<64)-1),a>>64,c&((1<<64)-1),c>>64) for a,c in b.Y],np.uint64)
    d=(np.unpackbits(X.view('u1'),axis=1,bitorder='little').astype(np.int8))
    return d[:,:b.m]-d[:,128:128+b.m]
def simplify(T,Y,n):
    # Join scaled copies of the incident trees at a central vertex.
    c=n+2;edges=[]
    for w,t in T:
        if w<=0:continue
        g,x=rooted(n,t)
        r=c-n-1
        def shift(j):return j if j<=n else int(j+r)
        edges.append([n+1,shift(x),int(w)])
        for a,b,t0 in g['edges']:
            edges.append([shift(a),shift(b),int(w)*t0])
        c+=g['vertices']-n-1
    return clean(dict(vertices=c,edges=edges),n)
def boost(b,allcheck=True):
    S=stateset(b);M=len(S);q=b.p.q[b.axis].astype(np.int16)
    p=b.p
    I=np.nonzero(np.all(S[:,:]!=0,axis=1))[0]
    print('fixed profiles',len(I),'total',len(S),'retained',b.m,b.r,p.time(),flush=True)
    pos=np.nonzero(q)[0];ex=np.nonzero(q==0)[0]
    # Test seeded fixed centers against all currently available profiles.
    selected=sorted(I,key=lambda j:b.K[j])
    W=np.asarray(b.K,dtype=int)+1
    rng=np.random.default_rng(11)
    Q=np.zeros((256,8),np.int16)
    pc=np.arange(256,dtype=np.uint8)
    Q=np.unpackbits(pc[:,None],axis=1,bitorder='little').astype(np.int16)
    maskbits=np.pad(q,(0,128-len(q))).reshape(16,8)@Q.T
    for count,i in enumerate(selected):
        if not len(p.N):break
        # A free coordinate on the outside always costs zero.
        A=np.packbits(S*S[i]<0,axis=1,bitorder='little')
        v=maskbits[np.arange(A.shape[1]),A].sum(1,dtype=np.int32)
        assert not (v<0).any()
        ind=np.flatnonzero(v==0)
        D=(S[ind]*S[i]<0)
        if allcheck:
            vals=D@p.V[:,b.axis].T
            nz=np.flatnonzero(vals.any(1))
            if len(nz):
                ids=pick(vals[nz])
                for k in ids:
                    j=ind[nz[k]]
                    g=simplify([(1,b.T[i]),(1,b.T[j])],None,b.n)
                    p.include(g)
        # If supports allow this flip, all containing disagreement sets flip too.
        for z in ex:
            if not len(p.N):break
            if not (p.V[:,b.axis[z]]).any():continue
            ok=D[:,z]
            if not ok.any():continue
            flip=D[ok].all(0)
            if flip[pos].any() or not (p.V[:,b.axis]@flip).any():continue
            candidates=ind[ok]
            U=(S[candidates]*S[i]>=0)
            use=[];remain=~flip
            while remain.any():
                sc=(U[:,remain]).sum(1)/W[candidates]
                j=np.argmax(sc)
                assert sc[j]>0
                use.append(int(candidates[j]));remain[U[j]]=False
            print('flip',i,z,b.axis[z],len(use),len(candidates),p.time(),flush=True)
            g=simplify([(2*len(use)-1,b.T[i])]+[(2,b.T[j]) for j in use],None,b.n)
            assert p.include(g)
        if count%120==0:print('centers',count,len(p.N),p.time(),flush=True)
def run():
    p=get('V7p_star0:2','wx',['wj','sw','wd'])
    if not len(p.N):p.finish();return
    b=prepare(p)
    pack=b.init()
    boost(b)
    if len(p.N):
        b.test=lambda at=0:None
        b.even(*pack,limit=27000)
        boost(b,False)
    p.show();p.finish()
if __name__=='__main__':run()
