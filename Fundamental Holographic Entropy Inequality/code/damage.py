import numpy as np,sys,json
from collections import Counter
from pathlib import Path
def analyze(Z,tag='V7p_corner_12',cap=12,cache=None):
    if type(Z) is str:Z=np.load('tmp/'+Z+'.npy')
    f=np.load(cache or f'tmp/short_{tag}_48_11.npz')
    P=f['P'];E=f['E'];X=f['X'];Y=f['Y'];C=f['C']
    print('unset',int((Z<0).sum()))
    B=[]
    for chunk in np.array_split(E,100):
        i,j,w=chunk.T
        ok=(np.bitwise_count(P[Z[i]]^P[Z[j]]).sum(1)>w)&(Z[i]>=0)&(Z[j]>=0)
        B.append(chunk[ok])
    B=np.concatenate(B)
    i,j,w=B.T
    print('bad',len(B),'radii',Counter(w.tolist()),'ends',len(set(i)|set(j)))
    x=np.abs(X[i].astype(int)-X[j])
    d=Y[Z[i]].astype(int)-Y[Z[j]]
    print('input diffs',Counter(x.argmax(1).tolist()))
    print('gaps',Counter((abs(d).sum(1)-w).tolist()))
    Cc=np.minimum(60,C)
    print('counts',Counter(Cc[np.r_[i,j]].tolist()).most_common(20))
    print('output diffs',Counter(tuple((t,k) for t,k in enumerate(b) if k) for b in d.tolist()).most_common(8))
    print('labels',len(set(Z[i])|set(Z[j])))
    print('prominent',Counter(Z[np.r_[i,j]].tolist()).most_common(10))
    for a,b,r in B[:cap]:
        print(int(a),int(b),C[a],C[b],r,''.join(map(str,X[a])),''.join(map(str,X[b])),''.join(map(str,Y[Z[a]])),''.join(map(str,Y[Z[b]])))
    return B
if __name__=='__main__':analyze(sys.argv[1])
