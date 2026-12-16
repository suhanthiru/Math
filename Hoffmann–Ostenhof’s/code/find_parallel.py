"""Find optional supporting inequalities for parallel.py with SciPy."""
import json
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from fourteen import FILE, SCALE, need, constraint
from find_fourteen import blocks, rounded
from parallel import targets, moments, CERT, verify

def solve(H,model,b,rows):
    Y=np.vstack([np.array(h)/SCALE for _,h,_ in model])
    A=sp.vstack([sp.csr_matrix(Y.T),-sp.block_diag([x for _,_,x in model])]).tocsr()
    k=Y.shape[0]
    if rows:
        F=sp.csr_matrix(np.array(rows).T/SCALE)
        A=sp.hstack([A,sp.vstack([F,sp.csr_matrix((A.shape[0]-6,F.shape[1]))])])
    C=sp.hstack([A,-A]).tocsr()
    n=A.shape[1]
    t=np.zeros(A.shape[0]);t[:6]=np.array(b)/SCALE-(.001 if not rows else .1)
    r=linprog(np.ones(2*n),A_ub=C,b_ub=t,method='highs')
    need(r.success,r.message)
    w=r.x[:n]-r.x[n:]
    for q in (1,10,100,1000,10000,100000,1000000,10000000):
        a=rounded(w[:k],q,model)
        v=constraint(H,a)
        z=[round(float(u)*q) for u in w[k:]]
        for m,row in zip(z,rows):
            v=[x+m*y for x,y in zip(v,row)]
        if rows and all(x<0 for x in v):
            return dict(moments=z,weights=a)
        if not rows and all(x<=q*y for x,y in zip(v,b)):
            return dict(scale=q,weights=a)
    raise ValueError('rounding')

def main():
    H=json.loads(FILE.read_bytes())['basis']
    model=blocks(H)
    data={'masks':{},'triples':{}}
    for m,b in targets(H):
        data['masks'][m]=solve(H,model,b,[])
        print(m,data['masks'][m]['scale'],flush=True)
    for name,R in moments(H)[1].items():
        data['triples'][name]=solve(H,model,[0]*6,R)
        print(name,len(R),flush=True)
    CERT.write_bytes((json.dumps(data,separators=(',',':'))+'\n').encode('ascii'))
    verify()

if __name__=='__main__':main()
