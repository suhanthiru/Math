"""Solve the restricted cutting-plane search and write integer candidates."""
from variations import *
import highspy as hp
class LP:
    def __init__(self):
        self.lp=hp.Highs()
        for key,val in [('output_flag',False),('threads',1),('primal_feasibility_tolerance',2e-8),('dual_feasibility_tolerance',1e-9)]:
            self.lp.setOptionValue(key,val)
    def columns(self,A,lo,hi,c):
        A=sparse.csc_matrix(A)
        S=self.lp.addCols(len(c),c,lo,hi,A.nnz,A.indptr,A.indices,A.data)
        assert S!=hp.HighsStatus.kError
    def rows(self,A,b):
        A=sparse.csr_matrix(A)
        S=self.lp.addRows(len(b),np.full(len(b),-hp.kHighsInf),b,A.nnz,A.indptr,A.indices,A.data)
        assert S!=hp.HighsStatus.kError
    def optimize(self):
        self.lp.run()
        status=self.lp.getModelStatus()
        if status!=hp.HighsModelStatus.kOptimal:
            self.lp.clearSolver()
            self.lp.run()
            status=self.lp.getModelStatus()
        assert status==hp.HighsModelStatus.kOptimal,status
        s=self.lp.getSolution()
        return np.array(s.col_value),-np.array(s.row_dual)

def save(file,d,g,c,cuts,sixlabels,dual,h):
    result=dict(shift=[round(float((np.sqrt(1+i*1e-6)-1)*1e12)) for i in g],
        delta={str(int(v)):int(round(y*1e5)) for v,y in zip(values,d)},
        hessian=[],mixed4=[],mixed2=[])
    for (k,j,z),y in zip(cuts,c):
        q=round(float(y*1e6))
        if q<=0:continue
        if k==6:result['hessian'].append([int(sixlabels[j]),z,q])
        else:result['mixed'+str(k)].append([int(j),z,q])
    Path(file+'.json').write_text(json.dumps(result,separators=(',',':')))
    np.savez(file+'.npz',h=h[dual>0],dual=dual[dual>0])

def optimize(name='tests',rounds=32,limit=250,subset=14500,roots=(2,4,6),ref=.5573):
    start=time.monotonic()
    def elapsed():return round(time.monotonic()-start,2)
    h,L,n,s=scores()
    top=np.argsort(-n/s)[:subset]
    h,L,n,s=h[top],L[top],n[top],s[top]
    data=Data(h,roots)
    A=sparse.csc_matrix(np.column_stack([data.weights@degree(ref),L,-s]))
    base=(n-ref*s)*1e6
    print('start',elapsed(),'low',min(n/s))
    active=np.arange(1700)
    used=set()
    stop=rounds
    lp=LP()
    a0=A.shape[1]
    lp.columns(A[:0],np.r_[np.full(a0-1,-limit),-hp.kHighsInf],np.r_[np.full(a0-1,limit),hp.kHighsInf],np.r_[np.zeros(a0-1),1.])
    lp.rows(A[active],-base[active])
    cuts=[]
    for step in range(stop+15):
        z,y=lp.optimize()
        dual=np.zeros(len(h));dual[active]=y
        resid=(base+A@z)/s
        viol=np.flatnonzero(resid>1e-6)
        if len(viol)>400:viol=np.argsort(-resid)[:400]
        print('%3d %7.2f'%(step,elapsed()),'active',len(active),'cols',A.shape[1],'use',int((z[a0:]>1e-7).sum()),'obj',round(z[a0-1],10),'gap',max(resid),'new',len(viol),flush=True)
        if len(viol)==0 or step%10==0:
            save(name+'%03d'%step,z[:a0-4],z[a0-4:a0-1],z[a0:],cuts,sixdata()[2],dual,h)
        if len(viol):
            assert not np.intersect1d(viol,active).size
            lp.rows(A[viol],-base[viol])
            active=np.r_[active,viol]
        if step>=stop:
            if not len(viol):break
            continue
        if len(viol)>80:continue
        costs=data.price(dual,ref)
        wish={2:2,4:7,6:40}
        best={};new=[]
        for val,k,j,v in costs:
            if k not in best:best[k]=round(val,10)
            if wish[k]<=0:continue
            key=(k,j,tuple(v))
            if key in used:continue
            used.add(key)
            new.append((k,j,v));wish[k]-=1
        print('price',best,'adding',len(new),flush=True)
        if not new and not len(viol):break
        if new:
            X=data.columns(new,ref)
            hi=np.array([{2:limit*20,4:limit*20,6:limit*.5}[k] for k,_,_ in new])
            lp.columns(X[active],np.zeros(len(new)),hi,np.zeros(len(new)))
            A=sparse.hstack([A,X],format='csc')
            cuts.extend(new)
if __name__=='__main__':
    args=sys.argv[1:]
    optimize(args[0] if args else 'test',int(args[1]) if len(args)>=2 else 32,int(args[2]) if len(args)>=3 else 250)
