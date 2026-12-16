"""Column generation for six-root curvature tests. No numerical output is trusted."""
from search import *
from correia import hessian as hs
from scipy import sparse
import time

def gram_coeffs(h):
    # For each J, each occurrence in a host contributes the averaged link.
    table={}
    for i,x in enumerate(h):
        for v in range(7):
            j,z=hs.deleted(int(x),v)
            J,iso=hs.canonical(j)
            links=hs.lookup(hs.LNK,z)[iso]
            u=((links[:,None]>>np.arange(15))&1).mean(axis=0)
            table.setdefault(J,[]).append((i,u))
    info={}
    for J,entries in table.items():
        i,u=zip(*entries)
        info[J]=(np.array(i),np.array(u))
    return info

def column(info,J,z,ref,n):
    ids,u=info[J]
    m=np.array([z[a]*z[b] for a,b in hs.E],float)
    return np.bincount(ids,weights=(ref*sum(z)**2-2*u@m)/7e6,minlength=n)
def solve_cuts():
    h,L,n,s=prepare()
    o=np.argsort(-n/s)[:12000]
    h,L,n,s=h[o],L[o],n[o],s[o]
    F=features(h)
    ref=.5573027
    A=np.column_stack((degree(ref)[F].sum(axis=1),L,-s))
    base=(n-ref*s)*1e6
    info=gram_coeffs(h)
    print('start',len(info),min(n/s),flush=True)
    extra=[]
    R=sparse.csc_matrix((len(h),0))
    top=np.arange(1850)
    start=time.time()
    for step in range(46):
        M=sparse.hstack([A[top],R[top]],format='csc')
        objective=np.zeros(M.shape[1]);objective[A.shape[1]-1]=1
        res=linprog(objective,A_ub=M,b_ub=-base[top],
            bounds=[(-80,80)]*(A.shape[1]-1)+[(None,None)]+[(0,35)]*R.shape[1],method='highs-ds')
        assert res.success,res.message
        x=res.x[:A.shape[1]];c=res.x[len(x):]
        d=x[:-4]; g=x[-4:-1]
        resid=(base+A@x+R@c)/s
        violations=np.flatnonzero(resid>1e-7)
        if len(violations)>400: violations=np.argsort(-resid)[:400]
        print(step,round(time.time()-start,1),len(top),len(extra),'active',np.sum(c>0),'LP',x[-1],'gap',max(resid),'new rows',len(violations),flush=True)
        if len(violations)==0 or step%3==0 or step==45:
            delta=np.rint(d*1e5).astype('i8')
            shifts=[int(round((np.sqrt(1+i*1e-6)-1)*1e12)) for i in g]
            cuts=[[J,z,int(round(y*1e6))] for (J,z),y in zip(extra,c) if round(y*1e6)>0]
            result=dict(shift=shifts,delta={str(int(v)):int(t) for v,t in zip(values,delta)},hessian=cuts)
            Path('trial%02d.json'%step).write_text(json.dumps(result,indent=1))
        if step==45: break
        dual=[(int(h[i]),float(y)) for i,y in zip(top,-res.ineqlin.marginals) if y>0]
        top=np.unique(np.r_[top,violations])
        if len(violations)>60:continue
        if step>=39:
            if not len(violations):break
            continue
        costs=hs.price(dual,ref)
        new=[]
        for val,J,restr,m,z in costs:
            if restr or (J,z) in extra:continue
            new.append(column(info,J,z,ref,len(h)))
            extra.append((J,z))
            if len(new)>=32:break
        print('cuts',len(new),'min',costs[0][0] if costs else None,flush=True)
        if not new and not len(violations):break
        if new:R=sparse.hstack([R,sparse.csc_matrix(np.array(new).T)],format='csc')
if __name__=='__main__': solve_cuts()
