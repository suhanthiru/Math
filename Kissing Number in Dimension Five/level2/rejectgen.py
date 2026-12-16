"""Prepare an exact finite refutation of an attempted sampled upper certificate."""
from separate import *
from grid import nearest
from reject import check
import gzip,json
from pathlib import Path
from types import SimpleNamespace

def main(name,parent,prop,label='trial1424',d1=14,d2=24):
    spec=SimpleNamespace(d1=d1,d2=d2,name=name,data=parent,edge=7,cut=0)
    M,xs,w,x,s=recover(spec)
    K=M.K
    L=equilibrate(K,xs,w)
    data=BASE/'scratch'
    Y=np.load(data/(name+'-state.npz'))['y']
    A,B,T=append_blocks(K,xs,w,7,False)
    assert len(Y)==K.n+A.shape[1]
    def lift(C):
        return [[round(float(t)*2**80) for t in row] for row in C]
    records=[]
    for b,D in zip(K.blocks,L):
        a,k=b.lam
        norm=np.array([K.scale[a,k,i] for l,p,i in b.basis])
        R=(np.linalg.cholesky(b.mat(Y)).T@D)*norm
        records.append([a,k,lift(R)])
    edge=[lift(np.linalg.cholesky(b.mat(Y)).T@D) for b,(kind,D) in zip(B,T)]
    Q=np.load(data/(prop+'-worst.npz'))
    holes=[]
    for j in [2,3,4]:
        Z=Q[f'x{j}']
        Z=Z[np.argsort(-Q[f'v{j}'])[:30]]
        for D in [16,32,64,128,256,512,1024,4096]:
            W=nearest(Z,D)
            y=scores(M,j,W,1)
            n=int(np.argmax(y))
            if y[n]>1.e-5:
                holes.append((j,D,[int(round(D*v)) for v in W[n]]))
                print('chosen',holes[-1],'numerical residual',y[n],flush=True)
                break
        else:raise RuntimeError('no low-denominator counterexample')
    out=BASE/'rejected'
    out.mkdir(exist_ok=True)
    z=dict(status='rejected',degrees=[d1,d2],blocks=records,left=edge[0],right=edge[1],violations=holes)
    file=out/(label+'.json.gz')
    file.write_bytes(gzip.compress(json.dumps(z,separators=(',',':')).encode('ascii'),compresslevel=9,mtime=0))
    check(file)
if __name__=='__main__':main(*sys.argv[1:])
