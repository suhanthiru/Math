"""Exact upper rank for the gauge and Euler images on all spectator jets."""
from jet_maps5 import *
def igr(A):
    # Exact integer Gram. All signed 64-bit intermediate sums are bounded.
    A=np.ascontiguousarray(A,dtype='i8')
    n,r=A.shape
    h=int(abs(A).max())
    assert h<2**50 and n<10**6
    if h*h*n<2**62:
        X=np.ascontiguousarray(A.T)
        return flint.fmpz_mat((X@A).tolist())
    low=A%(2**16)
    high=(A-low)//(2**16)
    if int(abs(high).max())**2*n<2**62:
        B=np.ascontiguousarray(np.column_stack([low,high]))
        a,b=np.ascontiguousarray(low.T),np.ascontiguousarray(high.T)
        G00=flint.fmpz_mat((a@B[:,:r]).tolist())
        G01=flint.fmpz_mat((a@B[:,r:]).tolist())
        G11=flint.fmpz_mat((b@B[:,r:]).tolist())
        return G00+(G01+G01.transpose())*2**16+G11*2**32
    raise ArithmeticError('Gram requires more digit blocks')
def piv(A):
    G=igr(A)
    # Obtain a proposed independent column set modulo a prime, verify rank over Q.
    Z=np.array(G.tolist(),dtype=object)
    A0=np.array(Z%Prime,dtype='i8')
    ids=independent(A0)
    assert len(ids)==G.rank()
    return np.array(ids,dtype='i4')
def raw_piece(k,mode,letter,v=None):
    if v is None:v=used_rev(mode,letter)[0]
    z=np.load(tmp/('piece%d%s%s%d.npz'%(k,mode,letter,v)))
    return z['act'],z['spec']
def reduced(k,gauge):
    if not gauge:
        X=[];Y=[]
        for mode in 'ab':
            ha,sa=raw_piece(k,mode,'A')
            hb,sb=raw_piece(k,mode,'B')
            assert np.array_equal(ha,-hb)
            X.append(ha);Y.append(np.column_stack((sa,-sb)))
        i=piv(np.vstack(X));j=piv(np.vstack(Y))
        print(k,'Euler ranks',len(i),len(j),'product',len(i)*len(j),flush=True)
        return [(dict(zip('ab',[u[:,i] for u in X])),dict(zip('ab',[v[:,j] for v in Y])))]
    A,a=raw_piece(k,'g','A',0)
    B,b=raw_piece(k,'g','A',1)
    out=[]
    for h in [1,-1]:
        U=A+h*B;V=a+h*b
        i=piv(U);j=piv(V)
        print(k,'gauge parity',h,'ranks',len(i),len(j),'product',len(i)*len(j),flush=True)
        if len(i)*len(j):out.append(({'g':U[:,i]},{'g':V[:,j]}))
    return out
def shuffle(k,mode,A,B):
    X,O=loworbs(4,mode,True)
    V,J=loworbs(k,mode,True)
    W,K=loworbs(4-k,mode,False)
    Z=np.zeros((len(X),A.shape[1],B.shape[1]),dtype='i8')
    assert int(abs(A).max())*int(abs(B).max())*6<2**62
    for I in combinations(range(4),k):
        rest=[i for i in range(4) if i not in I]
        a=J[keyid(X[:,I+(4,)],mode,True)]
        b=K[keyid(X[:,rest],mode,False)]
        Z+=A[a,:,None]*B[b,None,:]
    return Z.reshape(len(X),-1)
def image(gauge=False,save=False):
    t=perf_counter();T=[]
    for k in [2,3]:
        for A,B in reduced(k,gauge):
            Z=np.vstack([shuffle(k,mode,A[mode],B[mode]) for mode in A])
            T.append(Z)
            print('shuffle',k,gauge,Z.shape,abs(Z).max(),'secs',perf_counter()-t,flush=True)
    X=np.column_stack(T)
    print('shape',gauge,X.shape,'max',abs(X).max(),flush=True)
    W=igr(X)
    r=W.rank()
    print('joint exact row rank upper',gauge,r,'time',perf_counter()-t,flush=True)
    if save:np.save(tmp/('testg%d.npy'%gauge),X)
    return r
if __name__=='__main__':
    a=image(False);b=image(True)
    print('upper',a,b,a+b,flush=True)
    assert a+b==190
