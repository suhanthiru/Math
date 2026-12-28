"""Search for a sharp curve from a three-slot cone."""
from rung_solve import *
from rung_round import exact,gzip,json
def target(D,u,v):
    return sum((v-2*u)**(D.k-j)*u**(j-1)*Rungs.target(D,j) for j in range(1,D.k+1))
def run(n,pairs,steps=5000,shift=1.e-4):
    D,G,U,H,A=d=prep(n,True)
    m=numerical(d)
    D.target=lambda u,v:target(D,u,v)
    for u,v in pairs:
        print("parameter",u/v,flush=True)
        z=test(d,m,u,v,steps,shift)
        if z is None:continue
        np.save(f'work/curve{n}-{u}-{v}.npy',z)
        den,w=exact(A,D.target(u,v)@D.R,z)
        out={'k':n,'frames':[[int(i),K.tolist()] for (i,_,b),K in zip(G,U)],'weights':[[u,v,den,w]]}
        Path(f'work/curve{n}-{u}-{v}.json.gz').write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
if __name__=="__main__":
    run(4,[(1,3),(2,5),(3,7),(9,20),(7,15)],8000)
    run(3,[(2,5),(9,20),(7,15),(12,25),(49,100)],5000)
