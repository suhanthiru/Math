"""Admissible atom tables and local contributions for the strengthened program."""
from pathlib import Path
from itertools import combinations
import numpy as np
import tarfile, io, hashlib, json
from math import comb
BASE=Path(__file__).resolve().parent
DATA=BASE/'data'
def published():
    """Nyam-Osor (14,18), 12 Dec 2026. All output weights are the nearest binary64 ratios."""
    file=DATA/'newton_12dec.tar.gz'
    with tarfile.open(file) as ar:
        b=ar.extractfile('newton_12dec/q1418_it75_final_cert.npz').read()
    v=np.load(io.BytesIO(b),allow_pickle=False)
    assert str(v['zk'])=='14,18'
    xs=[np.zeros((1,0)),v['x2'],v['x3'],v['x4']]
    w=v['z_best']/v['rnc']
    return xs,w
def read_old(d):
    p=DATA if d!=16 else BASE.parent/'universal'
    raw=json.loads((p/f'witness_{d}_{d}.json').read_bytes())
    x=[np.zeros((1,0))]
    w=[raw['Nnum']]
    for s in [2,3,4]:
        x.append(np.array([u for k,u,z in raw['atoms'] if k==s],float)*2.**(-raw['Q']))
        w.extend(z for k,u,z in raw['atoms'] if k==s)
    return x,np.array(w)*2.**(-raw['ZQ'])
def grams(s,X):
    G=np.ones((len(X),s,s),dtype=X.dtype)
    iu=np.triu_indices(s,1)
    G[:,iu[0],iu[1]]=G[:,iu[1],iu[0]]=X
    return G
def h9(t):
    return (1-2*t)*t**4*(3+4*t)**2
def local(s,X,h=h9):
    """Unordered support contribution b_s(X), summed over all distinguished pairs."""
    G=grams(s,X)
    b=np.zeros(len(X),dtype=X.dtype)
    if s>=3:
        for i,j in combinations(range(s),2):
            z=[q for q in range(s) if q!=i and q!=j]
            d=G[:,i,z]-G[:,j,z]
            b+=h(G[:,i,j])*(d[:,0]**2 if s==3 else 2*d[:,0]*d[:,1])
    return b
def cuts(xs,h=h9):
    return np.concatenate([local(i+1,x,h) for i,x in enumerate(xs)])
def offsets(xs):return np.cumsum([0]+list(map(len,xs)))
def stats(xs,w):
    print('N', w[0],'weight range',w.min(),w.max())
    z=offsets(xs)
    for s,X in enumerate(xs,1):
        v=w[z[s-1]:z[s]]
        print(s,len(X),v.sum(),v.sum()/comb(43,s),np.percentile(v,[1,10,50,90,99]),local(s,X)@v)
    print('cut/N',cuts(xs)@w/w[0])
if __name__=='__main__':
    for d in (8,10,14,16,18):
        print('original',d)
        stats(*(read_old(d) if d!=18 else published()))
