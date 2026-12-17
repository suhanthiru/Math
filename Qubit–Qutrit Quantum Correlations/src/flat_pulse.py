"""A cutoff in the u integral permits switching between Hermitian and
skew-Hermitian tests. Different tests can be mixed before minimization.
All objectives here are lower bounds, not gaps.
"""
from flat_odd import *
from flat_reverse import rev
from flat_cut import fraction
from scipy.special import logit,expit
def pencil(g,Q):
    # Vectorized positive definite trust region pencil.
    m=g["met"][None]+Q
    a=np.linalg.inv(m[:,1:,1:])
    h=-(a@m[:,1:,0,None])[:,:,0]
    c=m[:,0,0]+(h*m[:,1:,0]).sum(1)
    v=g["V"][None]-a
    T=np.linalg.cholesky(.5*(v+adj(v))+2.e-13*np.eye(len(v[0])))
    G=np.linalg.inv(T)
    d,U=eigh(G@g['J']@adj(G))
    y=(adj(U)@G@h[:,:,None])[:,:,0]
    u=-1./d[:,-1]
    w=-1./d[:,0]
    for j in range(44):
        t=(u+w)*.5
        r=(d*(y/(1+t[:,None]*d))**2).sum(1)
        u=np.where(r>0.,t,u)
        w=np.where(r<0.,t,w)
    v=((y*y)/(1+(u+w)[:,None]*.5*d)).sum(1)
    return (c-v)/g["A"]

def options(g,mode="pulse"):
    W,avg=g["weights"]
    A=.5*(W+adj(W))
    S=.5j*(adj(W)-W)
    n=len(g["K"])
    # G[i,j] is the symmetric matrix multiplying T_ij
    def parts(X):
        t=X.reshape(2,n,9)
        return ((t/avg.ravel())[:,None]@adj(t[None])).real
    group=(parts(S)-parts(A)).reshape(4,n*n)
    x,z=g["x"],g["z"]
    M=g['op'][0];N=g['op'][1]
    cuts=np.array([.45,.57,.67,.74,.8,.86,.92,.96])
    if mode=="coarse":cuts=np.array([.61,.74,.84])
    ds=(np.array([t**3*quad(t*x) for t in cuts]).reshape(-1,4)@group).reshape(-1,n,n)
    Q=np.concatenate([np.array([M,N]),M+ds,N-ds])
    if mode in ("mix","extra"):
        ts=[Q]
        for z0 in [.2,.45,.7]:
            ts.extend([M+z0*(Q-M),N+z0*(Q-N)])
        Q=np.concatenate(ts)
    if mode=="extra":
        # Tests on the two off-diagonal blocks. For any fixed output p+-,
        # use only P_{rest}+T_{rest}=sigma and positivity to cap the cost.
        a,U=eigh(g['B'])
        Y=U@W@adj(U)
        Wa=Y[:,:,1:,0];Wb=Y[:,:,0,1:].conj()
        p=g["p"][0]
        p1=p*(1.+x[0])*.5
        p2=p-p1
        s=np.diag(g['B'])[1:]
        def one(t,Wa,Wb,p1,p2):
            Y=Wa+t*Wb
            v=Y.reshape(2,n*2)
            return ((Y.conj()/(s+(p2+t*t*p1))).transpose(1,0,2).reshape(n,4)@
                (quad(x)@v).reshape(2,n,2).transpose(1,0,2).reshape(n,4).T).real
        Q2=[]
        for t in [-.9,-.65,-.4,-.15,0.,.15,.4,.6,.8,.9]:
            Q2.extend([one(t,Wa,Wb,p1,p2),one(t,Wb,Wa,p2,p1)])
        Q=np.concatenate([Q,np.array(Q2)])
    return Q
def runone(B,x,z,kind,model,mode='pulse',detail=False):
    g=matrices1(B,x,z,model,kind=="real",weights=True)
    M=options(g,mode)
    cost=pencil(g,M)
    r=cost.argmax()
    if not detail:return cost[r]
    h=g.copy();h["op"]=(M[r],M[r],M[r]*0)
    d=reduced(h,0.,detail=True)
    assert abs(d['value']-cost[r])<2e-6,(d['value'],cost[r])
    return dict(test=int(r),**d)
def test():
    for name in ["flat-odd","flat-cut","flat-reverse"]:
        with open("results/"+name+".jsonl") as f:
            ts=sorted([json.loads(v) for v in f if '"log"' in v],key=lambda a:a['ratio'])
        for cut in sorted(set(v.get("cut",1.) for v in ts)):
            rs=[v for v in ts if v.get("cut",1.)==cut][:8]
            vals=[]
            for v in rs:
                h=matrices1(*parameter(np.array(v["v"])),v["model"],v["kind"]=="real",weights=True)
                for mode in ['pulse','mix','extra']:
                    M=options(h,mode)
                    c=pencil(h,M)
                    if v==rs[0]:print(name,cut,mode,'old',v['ratio'],'new',max(c)/v['e'],'i',np.argmax(c))
                    if mode=='pulse':
                        for i in range(len(M)):
                            q=h.copy();q['op']=(M[i],M[i],np.zeros_like(M[i]))
                            assert abs(c[i]-reduced(q,0.))<1e-6
                vals.append(max(c)/v['e'])
            print('min',min(vals),flush=True)
if __name__=='__main__':test()
