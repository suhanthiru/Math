"""Direct products and finite-state cancellation for three additional examples.
This file builds the tables. Independent positive checking uses boxcheck only.
"""
from hipgrid import *
from stars import masks
from encode import vector

def factor(tag):
    v,k,n,L,R,step,G=spec(tag)
    with np.load(f'tmp/grid_{tag}.npz') as f:
        Z=f['Z'].astype(np.int16);X=f['X']
    radix=[1]
    for m,a in L:radix.append(radix[-1]*(a+1))
    r=np.array(radix[:-1],np.int64)
    keys=X@r
    assert (keys[1:]>keys[:-1]).all()
    rules=[]
    for i,(m,a) in enumerate(L):
        for j,(w,b) in enumerate(L):
            if i>=j or G[i]!=G[j]:continue
            if not (m&w):rules.append((i,j,-1,0))
            if m&w==m:rules.append((i,j,1,b))
    def apply(inp):
        x=np.array([inp[m] for m,a in L],np.int16).T.copy()
        for _ in range(150):
            changed=False
            for i,j,d,b in rules:
                h=np.minimum(x[:,i],b-d*x[:,j])
                if not h.any():continue
                changed=True
                x[:,i]-=h;x[:,j]+=d*h
            if not changed:break
        key=x@r
        ix=np.searchsorted(keys,key)
        assert (keys[ix]==key).all()
        return {m:y for (m,b),y in zip(R,Z[ix].T)}
    return v,L,R,apply

def mmi(A,B,C):
    def mask(t):return sum(1<<'ABCDEFG'.index(c) for c in t)
    a,b,c=map(mask,(A,B,C))
    v=vector(7,f'{A}{B}+{A}{C}+{B}{C}>={A}+{B}+{C}+{A}{B}{C}')
    _,L,R=terms(v)
    def apply(E):
        u,w,z=E[a+b],E[a+c],E[b+c]
        return {a:u*w*(1-z),b:u*z*(1-w),c:w*z*(1-u),a+b+c:np.maximum(np.maximum(u,w),z)}
    return v,L,R,apply
def swap(m):
    return (m&7)|((m&24)<<2)|((m&96)>>2)

def relabel(f,p):
    v,L,R,action=f
    m=masks(7);V=dict(zip((p(a) for a in m),v))
    def apply(E):return {p(a):y for a,y in action({a:E[p(a)] for a,b in L}).items()}
    return [V[a] for a in m],[(p(a),b) for a,b in L],[(p(a),b) for a,b in R],apply

def extra(tag):
    if tag=='X7':return [relabel(factor('P7'),swap)]
    if tag=='E5':return [mmi('D','BG','CF'),mmi('E','BF','CG')]
    if tag=='halfVP':return []
    raise ValueError(tag)

def run(tag):
    v,k,n,L,R,step,G=spec(tag)
    assert k==2
    V= factor('V7p')
    P= factor('P7split')
    add=extra(tag)
    assert np.array_equal(np.array(V[0])+P[0]+sum([2*np.array(A[0]) for A in add],np.zeros(127,dtype=int)),np.array(v)*2)
    # All inputs are merged. Endpoint indices avoid overflow in products
    # of the large uncompressed integer radices.
    X,E=box([(m,1) for m,b in L],[1]*len(L),G)
    pin={m:a for m,a in L}
    zero=np.zeros(len(X),np.int16)
    # MMI and relabeled P inputs are on the exterior diagonal.
    x={m:(t>0).astype(np.int16) for (m,a),t in zip(L,X.T)}
    output={}
    def contrib(Y,s=1):
        for m,a in Y.items():output[m]=output.get(m,zero)+s*a
    for _,left,_,action in add:
        contrib(action({m:x[m]*a for m,a in left}),2)
    Vinput={m:x[m]*a if m in x else output.pop(m,zero) for m,a in V[1]}
    Pinput={m:x[m]*a if m in x else zero for m,a in P[1]}
    # BCFG has a two-slot unit left block in P. The two other state
    # coordinates are single slots of V'. Use a common multiple of possible
    # periods, or simply run through all 12 states at every exterior input.
    right=dict(R)
    seen=[];settled=None
    for h in range(14):
        Y=V[3](Vinput);Pinput[102]=Y.pop(102)
        Z=P[3](Pinput)
        Vinput[62]=Z.pop(62);Vinput[94]=Z.pop(94)
        state=4*Pinput[102]+2*Vinput[62]+Vinput[94]
        if h==12:
            settled=({m:y.copy() for m,y in Y.items()},{m:z.copy() for m,z in Z.items()})
        if h==13:
            for f,b in zip([Y,Z],settled):
                for m,t in f.items():assert (t==b[m]).all()
        if h and (state==seen[-1]).all():break
        seen.append(state)
    contrib(Y);contrib(Z)
    assert set(output)==set(right),(set(output)-set(right),set(right)-set(output))
    Z=np.stack([output[m] for m,a in R],axis=1)
    assert np.all(Z>=0) and np.all(Z<=np.array([a for m,a in R]))
    print(tag,'feedback',h+1,flush=True)
    np.savez(f'tmp/grid_{tag}.npz',X=X,Z=Z,k=k,q=v,steps=step,groups=G)
    save(tag,Z)
if __name__=='__main__':
    for tag in sys.argv[1:]:run(tag)
