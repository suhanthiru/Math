"""Search restriction to vertices of small propagated domains. No UNSAT conclusion is used as a certificate."""
import numpy as np
from pysat.solvers import Solver
import time,sys
from pathlib import Path

def solve(k=4,t='V7p_corner_12',log=False,dll='g4',filename=None):
    t0=time.monotonic()
    def now():return round(time.monotonic()-t0,2)
    f=np.load(filename or ('tmp/short_'+t+'_48_11.npz'))
    C=f['C'];D=f['D'][:,:k].copy();P=f['P'];E=f['E']
    subset=(C>=2)&(C<=k)
    I=np.flatnonzero(subset)
    offset=np.cumsum(C*subset)-C*subset+1
    num=int(offset[-1]+C[-1]*subset[-1]-1)
    s=Solver(name=dll)
    add=s.add_clause
    if log:
        assumptions=(num+I+1).tolist()
    else:assumptions=[]
    for x in I.tolist():
        v=int(offset[x]);c=int(C[x])
        clause=list(range(v,v+c))
        if log:clause.append(-num-x-1)
        add(clause)
        # A selected set of labels may contain more than one. Restrict to one.
        for j in range(1,c):
            for i in range(j):add([-v-i,-v-j])
    edges=E[subset[E[:,0]]&subset[E[:,1]]]
    print('small',k,len(I),num,len(edges),now(),flush=True)
    # In each direction exclude a label whose support is absent.
    x,y,d=edges.T
    ar=np.arange(k)
    for l in range(0,len(edges),16000):
        i,j,w=edges[l:l+16000].T
        u=P[D[i]];v=P[D[j]]
        m=np.bitwise_count(u[:,:,None,:]^v[:,None,:,:]).sum(-1)<=w[:,None,None]
        mi=ar<C[i,None];mj=ar<C[j,None]
        m &= mi[:,:,None] & mj[:,None,:]
        for a,b,ok,valid in [(i,j,m,mi),(j,i,m.transpose(0,2,1),mj)]:
            src=offset[a,None]+ar
            dst=offset[b,None]+ar
            sel,q=np.where(valid&(ok.sum(2)<C[b,None]))
            yes=ok[sel,q]
            vs=-src[sel,q]
            targets=dst[sel]
            if log:flags=(-num-b[sel]-1).tolist()
            # A disabled vertex may simply set all its labels false.
            signs=np.where(yes,targets,0).tolist()
            if not log:
                for v,row in zip(vs.tolist(),signs):add([v]+[z for z in row if z])
            else:
                for v,row,z0 in zip(vs.tolist(),signs,flags):add([v,z0]+[z for z in row if z])
    print('built',s.nof_vars(),s.nof_clauses(),now(),flush=True)
    s.conf_budget(100000)
    r=s.solve_limited(assumptions=assumptions)
    print('small OK',r,s.accum_stats(),now(),flush=True)
    if not r:
        if r is False and log:
            H=s.get_core()
            print('core',len(H),H[:10],now(),flush=True)
            for _ in range(5):
                if s.solve(assumptions=H):raise AssertionError
                H=s.get_core()
                np.save(f'tmp/smallcore_{t}_{k}.npy',np.array(H)-num-1)
                print('core',len(H),now(),flush=True)
        return
    sol=np.array([False]+[v>0 for v in s.get_model()[:num]])
    Z=np.full(len(C),-1,np.int32)
    m=sol[np.minimum(num,offset[I,None]+ar)]&(ar<C[I,None])
    assert (m.sum(1)==1).all()
    Z[I]=D[I,m.argmax(1)]
    np.save(f'tmp/smallsol_{t}_{k}.npy',Z)
    return Z
if __name__=='__main__':solve(int(sys.argv[1]),log='log' in sys.argv)
