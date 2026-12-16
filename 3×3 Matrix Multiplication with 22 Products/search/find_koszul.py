"""Find triangular Koszul minors. Floating point is used for discovery only."""
from scout import *
def skew(v):
    x,y,z=v
    return np.array([[0,z,-y],[-z,0,x],[y,-x,0]])
def rank(A):
    return np.linalg.matrix_rank(A,tol=1e-7) if A.size else 0
def null(A):
    return np.linalg.svd(A,full_matrices=(A.shape[0]<A.shape[1]))[2][rank(A):]
def normalize(t):
    z=t[np.abs(t)>1e-7][0]
    return tuple(np.round(t/z,6))

def certificate(a,b,c,h,trial=500):
    g=[i for i in range(23) if i not in h]
    p=next(t for t in it.combinations(range(9),3) if rank(c[h][:,t])==3)
    goal=2*len(h)-1
    K=sum(np.kron(np.outer(a[i],b[i]),skew(c[i,list(p)])) for i in h)
    A=a[g];B=b[g];wh=list(it.combinations(range(len(g)),8));U,s,V=np.linalg.svd(A[wh])
    S=V[s[:,-1]>1e-8,-1]
    Q=sorted(set(map(normalize,S)),key=lambda u: ((abs(A@u)>1e-7).sum(),u))
    cand=[]
    for u in Q:
        D=B[abs(A@u)>1e-7]
        for t in np.array(sorted(set(map(normalize,(w for w in c[h][:,p] if w.any()))))):
            H=np.kron(D,skew(t))
            k=np.kron(u,t)@K
            if rank(K@null(H).T)>=goal and rank(k[None,:]@null(H).T):
                cand.append((H,k,u,t))
    def visit(C,used,limit):
        n=len(used)
        if n==goal:
            rows=[]
            for i in used:
                r=np.kron(cand[i][2],cand[i][3])
                assert np.allclose(r,r.round())
                rows.append(r.round().astype(int).tolist())
            return {"H":h,"coords":list(p),"rows":rows}
        if limit[0]<=0:return
        opts=[]
        for idx,(H,k,u,t) in enumerate(cand):
            r=k@C.T
            if np.linalg.norm(r)<1e-7:continue
            M=H@C.T
            if np.linalg.norm(M)<1e-7:
                return visit(null(r[None,:])@C,used+[idx],limit)
            X=null(M)@C
            if len(X)<goal-n or rank(K@X.T)<goal-n:continue
            w=k@X.T
            if np.linalg.norm(w)<1e-7:continue
            opts.append((-len(X),idx,null(w[None,:])@X))
        limit[0]-=1
        for _,idx,Y in sorted(opts):
            hit=visit(Y,used+[idx],limit)
            if hit:return hit
    return visit(np.eye(27),[],[trial])

def main():
    rows=[]
    for mode in range(3):
        a,b,c=np.roll(L,-mode,axis=0)
        hs=np.array(list(it.combinations(range(23),6)))
        for h in hs[np.linalg.matrix_rank(c[hs])<=3].tolist():
            hit=certificate(a,b,c,h)
            print(mode,h,bool(hit),flush=True)
            if hit:rows.append(dict(mode=mode,**hit))
    assert len(rows)==12
    (HERE/"koszul.json").write_text(json.dumps(rows,separators=(',',':'))+"\n")
if __name__=="__main__":
    main()

