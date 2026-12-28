"""Optional search/rounding for the three-level four-site certificate."""
from rung_solve import *
from math import lcm
import gzip,json
def exact(A,b,z,pow2=70):
    z0=np.array([round(float(t)*2**pow2) for t in z],object)
    r=b.astype(object)*2**pow2-z0@A
    F=A.T.astype(float)
    F/=np.maximum(1.,la.norm(F,axis=0))
    rank=mat(A).rank()
    _,_,rows=la.qr(F,mode="economic",pivoting=True)
    rows=rows[:rank]
    _,_,cols=la.qr(F[:,rows].T,mode="economic",pivoting=True)
    cols=cols[:rank]
    S=mat(A[rows][:,cols].T)
    assert S.det()
    y=S.solve(mat(r[cols,None]))
    m=lcm(*(int(y[i,0].denominator) for i in range(rank)))
    w=z0*m
    for i,j in enumerate(rows):
        w[j]+=int(m*y[i,0])
    den=m*2**pow2
    assert not np.any(w@A-b.astype(object)*den)
    print("exact rank",rank,"bits",den.bit_length(),flush=True)
    return [den,w.tolist()]
def produce(k,pairs,filename,use_fit=False,steps=10000):
    D,G,U,H,A=data=prep(k,True)
    m=numerical(data)
    terms=[]
    for j,c in pairs:
        path=Path("work",f"rungfit{j}.npy")
        if use_fit:z=np.load(path,allow_pickle=False)
        else:z=test(data,m,j,c,steps,.0001)
        assert z is not None
        den,w=exact(A,D.target(j,c)@D.R,z)
        terms.append([j,c,den,w])
    out={'k':k,'frames':[[int(i),K.tolist()] for (i,_,b),K in zip(G,U)],'weights':terms}
    Path(filename).write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':
    import sys
    produce(4,[(j,1) for j in (1,2,3)],'graded4.json.gz','cache' in sys.argv)
