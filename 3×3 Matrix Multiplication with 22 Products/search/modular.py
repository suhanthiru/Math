"""Odd-prime discovery experiment. See README for the exact search family."""
from scout import L,T,cp,HERE,jac
from fractions import Fraction
from itertools import combinations
import numpy as np
import json

def inv(p):
    return np.array([0]+[pow(i,-1,p) for i in range(1,p)])

def reduce_rows(X,p,end=None):
    A = X.copy()%p
    piv = []
    for j in range(A.shape[1] if end is None else end):
        k = len(piv)
        nz = np.flatnonzero(A[k:,j])
        if not nz.size: continue
        z = k+nz[0]
        A[[k,z]] = A[[z,k]]
        A[k] = (A[k]*pow(int(A[k,j]),-1,p))%p
        idx = np.flatnonzero(A[:,j])
        idx = idx[idx!=k]
        A[idx] = (A[idx] - A[idx,j:j+1]*A[k])%p
        piv.append(j)
    return A,piv

def solve(A,B,p):
    R,P = reduce_rows(np.column_stack([A,B]),p,A.shape[1])
    if R[len(P):,A.shape[1]:].any():
        return None
    X = np.zeros((A.shape[1],B.shape[1]),dtype=np.int64)
    X[P] = R[:len(P),A.shape[1]:]
    assert np.array_equal((A@X-B)%p, np.zeros_like(B))
    return X

def quotient(A,B,p):
    R,P = reduce_rows(B,p)
    C = (A - A[:,P]@R[:len(P)])%p
    assert not C[:,P].any()
    return np.delete(C,P,axis=1)

def normalize(M,p):
    assert M.any(axis=1).all()
    return (M*inv(p)[M[np.arange(len(M)),np.argmax(M!=0,axis=1)]][:,None])%p

def projective_lines(Q,p):
    """Yield each line determined by distinct normalized nonzero rows once."""
    for i,q in enumerate(Q):
        h = np.flatnonzero(q)[0]
        # Directions after quotienting by q coincide exactly on lines through q.
        V = (Q - Q[:,h:h+1]*q)%p
        V[i] = q
        N = normalize(V,p).astype(np.uint8)
        row = np.ascontiguousarray(N).view(np.dtype((np.void,N.shape[1]))).ravel()
        perm = np.argsort(row)
        cuts = np.r_[0,np.flatnonzero(row[perm[1:]]!=row[perm[:-1]])+1,len(perm)]
        for k in np.flatnonzero(np.diff(cuts)>=2):
            group = perm[cuts[k]:cuts[k+1]]
            if group.min()>i: yield [i]+list(group)

def dictionary(H,p):
    forms = {}
    for i,j in combinations(H,2):
        def vecs(U):
            return np.vstack([U[i]+x*U[j] for x in range(p)]+[U[j]])%p
        for a in normalize(vecs(L[0]),p):
            for b in normalize(vecs(L[1]),p):
                forms[tuple(np.outer(a,b).ravel()%p)] = (a,b)
    return np.array(list(forms.keys())),np.array(list(forms.values()))

def lift(x,target,p,power=5):
    """Successive Newton corrections mod p^k, free variables set to zero."""
    J = jac(x,np.ones_like(x,dtype=bool))
    mod = p
    checks = []
    for k in range(1,power):
        err = target-cp(x)
        assert not (err%mod).any()
        rhs = (err//mod).reshape(-1,1)
        delta = solve(J,rhs,p)
        if delta is None:
            return dict(power=k,failed_next=True)
        x = x + mod*delta.reshape(x.shape)
        mod *= p
        # The experiment uses mod <= 7**5, so 23 products fit int64.
        checks.append(int(np.count_nonzero((target-cp(x))%mod)))
        assert checks[-1]==0
    # Unique small rationals once 2*bound**2 < mod.
    bound = int(np.sqrt((mod-1)//2))
    def reconstruct(t):
        for den in range(1,bound+1):
            if den%p==0: continue
            z = (int(t)*den + mod//2)%mod - mod//2
            if abs(z)<=bound:
                return Fraction(z,den)
        return None
    r = np.vectorize(reconstruct,otypes=[object])(x)
    if any(v is None for v in r.flat):
        return dict(power=power,lift_errors=checks,reconstruction=False)
    # Python Fraction arithmetic on all 729 entries.
    err = int(np.count_nonzero(cp(r)-target))
    if err==0 and np.array_equal(target,T) and x.shape[1]==22:
        (HERE/f"verified_lift_{p}.json").write_text(json.dumps(
            [[[str(z) for z in w] for w in t] for t in r.transpose(1,0,2)])+"\n")
    return dict(power=power,lift_errors=checks,reconstruction=True,exact_errors=err)

def search(H,p):
    kept = [i for i in range(23) if i not in H]
    K = (L[0,kept,:,None]*L[1,kept,None,:]).reshape(17,81)
    B = np.vstack([K,T.reshape(81,9).T])
    X,V = dictionary(H,p)
    R = quotient(X,K,p)
    Y = quotient(X,B,p)
    assert R.shape[1]==64 and Y.shape[1]==61
    z = np.flatnonzero(~Y.any(axis=1))
    non = np.flatnonzero(Y.any(axis=1))
    qs,ix = np.unique(normalize(Y[non],p),axis=0,return_inverse=True)
    ix = ix.ravel()
    classes = [list(non[ix==i]) for i in range(len(qs))]
    # One- or two-point lines cannot supply five candidates if this holds.
    sizes = sorted(map(len,classes))
    assert len(z)+sum(sizes[-2:])<5
    counts = {}
    hits = []
    for line in projective_lines(qs,p):
        selected = list(z)+sum((classes[i] for i in line),[])
        m = len(selected)
        counts[m] = counts.get(m,0)+1
        if m<5: continue
        _,cols = reduce_rows(R[selected].T,p)
        if len(cols)<5: continue
        assert len(cols)==5
        new = [selected[i] for i in cols]
        coefs = solve(np.vstack([K,X[new]]).T,T.reshape(81,9),p)
        assert coefs is not None
        seed = np.array([np.vstack([L[j,kept],V[new,j]]) for j in [0,1]]+[coefs])%p
        assert not ((cp(seed)-T)%p).any()
        hits.append(lift(seed,T,p))
    return dict(prime=p,omitted=[i+1 for i in H],dictionary=len(X),points=len(qs),
                zero=len(z),rich_lines_by_candidate_count=counts,seeds=len(hits),lifts=hits)

def control(p):
    # Puncture T by omitting the last singleton. Introduce a nontrivial gauge.
    # Invoke the same full Jacobian used by the discovery branch.
    X = L[:,:22].copy()
    target = T.copy()
    target[8,8,8] -= 1
    assert np.array_equal(cp(X),target)
    X[1] *= 2
    X[0] *= pow(2,-1,p)
    r = lift(X%p,target,p)
    assert r.get("exact_errors")==0
    return r

if __name__=="__main__":
    Hs = [[0,1,2,3,4,19],[0,10,11,12,14,21],[2,9,15,16,17,20],[6,7,8,9,10,22]]
    records = []
    for p in [3,5,7]:
        ctr = control(p)
        print(p,ctr,flush=True)
        for H in Hs:
            rec = search(H,p)
            rec["punctured_control"] = ctr
            records.append(rec)
            print(rec,flush=True)
    (HERE/"modular.json").write_text(json.dumps(records,indent=1)+"\n")

