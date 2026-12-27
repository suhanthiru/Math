"""Independent exact replay of Tomar's four-qutrit data (Zenodo 25668346).

Requires Python >= 3.11, numpy >= 2 and python-flint 0.9.0. Work in this
directory. Uses integer products in binary64 under explicit size bounds.
See verification.md for the arithmetic and the orbit compression.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import permutations, combinations_with_replacement, product
from math import lcm, prod, gcd
from pathlib import Path
import json
import lzma
import pickle
import time

import flint
import numpy as np

BASE = Path(__file__).resolve().parent
SOURCE = BASE / 'release_k4/certs/cert_k4_d3_t4979_10000.pkl.xz'
HASH = 'dce9c7ec07ccae192c37943785ef47f746e6dabfe176835b481d93673958b280'
L = 162**4
T = Q(4979, 10000)
FAM = {'31':'aaab', '13':'bbba', '22':'aabb', '40':'aaaa', '04':'bbbb'}
PERM = list(permutations(range(4)))
MAXP = 2**22
START = time.monotonic()


def log(*msg):
    print('[%.1fs]' % (time.monotonic()-START), *msg, flush=True)


class Loader(pickle.Unpickler):
    def find_class(self, module, name):
        assert (module, name) in [('numpy._core.multiarray', '_reconstruct'),
                                  ('numpy', 'dtype'), ('numpy', 'ndarray')]
        return super().find_class(module, name)


def data():
    assert sha256(SOURCE.read_bytes()).hexdigest() == HASH
    with lzma.open(SOURCE) as f:
        c = Loader(f).load()
    assert (c['k'], c['d'], Q(c['t'])) == (4, 3, T)
    return c


@cache
def tuples(n, k):
    return np.array(list(combinations_with_replacement(range(n), k)), dtype=np.int32)


def encode(x, n):
    return x @ (n ** np.arange(x.shape[-1]-1, -1, -1, dtype=np.int32))


@cache
def unordered(n, k):
    # Ordered k-tuples -> index of the sorted tuple
    t = tuples(n, k)
    m = np.zeros(n**k, dtype=np.int32)
    m[encode(t,n)] = np.arange(len(t))
    if k == 0:
        return m
    a = np.indices([n]*k, dtype=np.int32).reshape(k, -1).T
    return m[encode(np.sort(a,axis=1), n)]


def orbit_map(f):
    # Site permutations have already been quotiented out.
    w = tuples(24, 4)
    gen = [np.array([PERM.index(tuple(np.argsort(p))) for p in PERM])]
    for i in range(3):
        if FAM[f][i] != FAM[f][i+1]:
            continue
        s = list(range(4))
        s[i], s[i+1] = s[i+1], s[i]
        gen.extend(np.array([PERM.index(tuple(a[b[j]] for j in range(4)))
                             for p in PERM for a,b in [(p,s) if side else (s,p)]])
                   for side in (0,1))
    moves = [(unordered(24,4)[encode(g[w],24)], g) for g in gen]
    label = np.arange(len(w)*24, dtype=np.int32).reshape(-1,24)
    while True:
        old = label.copy()
        for rows, cols in moves:
            np.minimum(label, label[np.ix_(rows,cols)], out=label)
        if np.array_equal(old,label):
            break
    return np.unique(label.ravel(), return_inverse=True)[1].ravel()


@cache
def pairs(n, k):
    # ket and bra digit arrays of the ones of each permutation matrix
    bra = np.array(list(product(range(n), repeat=k)),dtype=np.int64)
    return [(bra[:,np.argsort(p)], bra) for p in permutations(range(k))]


def gram(n):
    ops = np.array([encode(a,n) for a,_ in pairs(n,4)])
    g = (ops[:,None,:] == ops[None,:,:]).sum(axis=2)
    M = flint.fmpz_mat(g.tolist())
    K, nullity = M.nullspace()
    A = flint.fmpq_mat(M)
    U = flint.fmpq_mat([[int(K[i,j]) for j in range(nullity)] for i in range(24)])
    P = U * (U.transpose() * U).inv() * U.transpose()
    R = (A+P).inv() - P
    assert A*R == R*A and A*R*A == A and R*A*R == R and R.transpose()==R
    return 24-nullity, max(sum(abs(Q(str(R[i,j]))) for j in range(24)) for i in range(24))


def basis(m):
    x = np.asarray(m)
    assert np.issubdtype(x.dtype, np.signedinteger) and x.min()>=-1 and x.max()<=1
    return x.astype(np.int64)


def gram_entry(u,v):
    # Rewire |u><v|. A conjugated ket slot uses a bra index and conversely.
    u,v = u.split(),v.split()
    assert len(u)==len(v)==4 and all(x in ('a','b','a*','b*') for x in u+v)
    assert [len(x) for x in u]==[len(x) for x in v]
    ket = ''.join((x if len(x)==1 else y)[0] for x,y in zip(u,v))
    bra = ''.join((y if len(x)==1 else x)[0] for x,y in zip(u,v))
    assert sorted(ket)==sorted(bra)
    f = str(ket.count('a'))+str(ket.count('b'))
    def order(w):
        return next(p for p in PERM if ''.join(FAM[f][j] for j in p)==w)
    return f, order(ket), order(bra), tuple(len(x)==2 for x in u)


def local_block(J, rule, n):
    f, k, l, mask = rule
    assert len(J)==n**4
    out = []
    for a,b in pairs(n,4):
        i,j = a[:,k], b[:,l]
        x = J[encode(np.where(mask,j,i),n)]
        y = J[encode(np.where(mask,i,j),n)]
        out.append((x.T @ y).ravel())
    return np.array(out).T


def equality_terms(c):
    # Validate the actual constraints, including the identification of the
    # three surviving letters on every site and on the auxiliary space.
    mods = {m:basis(v) for m,v in c['eq_modules'].items()}
    @cache
    def local(n, slot, order, kind, names):
        out=[]
        for a,b in pairs(n,4):
            same = a[:,slot]==b[:,slot]
            if kind=='del':
                i,j = encode(a[same][:,order],n), encode(b[same][:,order],n)
                pieces = [(J[i].T @ J[j]).ravel() for J in map(mods.get,names)]
            else:
                assert n==2 and kind=='stiefel_aux'
                pieces=[]
                for J in map(mods.get,names):
                    val=2*(J[encode(a,n)].T @ J[encode(b,n)])
                    for z in range(2):
                        i,j=a[same].copy(), b[same].copy()
                        i[:,slot]=j[:,slot]=z
                        val -= J[encode(i,n)].T @ J[encode(j,n)]
                    pieces.append(val.ravel())
            out.append(np.concatenate(pieces))
        return np.array(out).T
    for name,g in c['eq_groups'].items():
        is_st = name.startswith('stiefel')
        weight=g['lam_int']
        assert all(type(x) is int for x in weight.flat) and g['lam_den']>0
        signatures=[]
        for part in g['parts']:
            f,s = part['family'],part['sign']
            specs=part['local']
            _,slot,order,_,_=specs[0]
            assert sorted((slot,)+order)==list(range(4)) and s in (-1,1)
            assert len(specs)==5 and specs[:4]==[specs[0]]*4
            for pos,(n,i,r,kind,names) in enumerate(specs):
                assert n==(2 if pos==4 else 3) and (slot,order)==(i,r)
                assert kind==('stiefel_aux' if pos==4 and is_st else 'del')
            signatures.append((''.join(FAM[f][i] for i in order),s))
            if is_st:
                assert FAM[f][slot]=='a' and len(g['parts'])==1
            A,B = local(*specs[0]), local(*specs[-1])
            assert weight.shape==(len(A),)*4+(len(B),)
            yield f, s, weight, g['lam_den'], A,B
        if not is_st:
            assert len(signatures)==2 and signatures[0][0]==signatures[1][0]
            assert signatures[0][1]+signatures[1][1]==0

def height(x):
    return max(abs(int(x.min())), abs(int(x.max())))


def denom(b):
    return b['zden']*b['Wden']**2


def prepare(c):
    mods = {m:basis(v) for m,v in c['modules'].items()}
    eq = list(equality_terms(c))
    groups = defaultdict(list)
    for b in c['blocks']:
        groups[tuple(b['rows'])].append(b)
    nu = Q(c['nu'])
    D = lcm(T.denominator**4*L, nu.denominator*L, *(t[3] for t in eq),
            *(denom(b) for b in c['blocks']))
    # Bound one numerator on an individual word, then multiply by all words.
    H = (D//(T.denominator**4*L)) * (81*(T.denominator+T.numerator))**4 * 16
    H += D * nu
    assert H.denominator==1
    H=int(H)
    for f,s,w,den,A,B in eq:
        H += (D//den)*height(w)*int(w.size)*height(A)**4*height(B)
    prepared=[]
    for rows,blocks in groups.items():
        site = sorted(set(m for b in blocks for m in b['modules'][:4]))
        aux = sorted(set(b['modules'][4] for b in blocks))
        loc={}
        def slices(keys):
            start=0
            for m in keys:
                r = mods[m].shape[1]**2
                loc[m]=slice(start,start+r)
                start+=r
            return start
        assert not (set(site)&set(aux))
        q,h = slices(site),slices(aux)
        assert (q,h)==(23,14)
        pairspec=[]
        for i,u in enumerate(rows):
            for j,v in enumerate(rows):
                if j<i:
                    continue  # paired with transpose by inversion of all word letters
                rule = gram_entry(u,v)
                A = np.vstack([local_block(mods[m],rule,3) for m in site])
                B = np.vstack([local_block(mods[m],rule,2) for m in aux])
                pairspec.append((i,j,rule[0], A,B))
        amax = max(height(t[3]) for t in pairspec)
        bmax = max(height(t[4]) for t in pairspec)
        assert max(amax,bmax)<=81
        for b in blocks:
            W,Z = b['W'], b['Zint']
            d=tuple(mods[m].shape[1] for m in b['modules'])
            n,r=prod(d),len(Z)
            assert 1<=r<=201 and Z.shape==(r,r) and W.shape==(len(rows)*n,r)
            assert W.dtype==np.int64 and all(type(z) is int for z in Z.flat)
            assert np.array_equal(Z,Z.T) and b['Wden']>0 and b['zden']>0
            char=flint.fmpz_mat(Z.tolist()).charpoly()
            assert all((-1)**i * char[r-i]>=0 for i in range(r+1))
            H += (D//denom(b))*W.size**2*height(W)**2*height(Z)*amax**4*bmax
            b['shape']=d
            b['slice']=tuple(loc[m] for m in b['modules'])
        prepared.append((pairspec, blocks))
    return D,H*24**5,eq,prepared


def reduce(x,p):
    # Nearest integer quotient. Both summands in this subtraction are
    # integers of magnitude < 2^53. No approximation survives reduction.
    x -= np.rint(x/p)*p
    assert np.max(x)<p and np.min(x)>-p
    return x


@cache
def fold(q,h):
    return (unordered(q,4)[:,None]*h+np.arange(h,dtype=np.int32)).ravel()


@cache
def stage(q,k):
    x=tuples(q,k)
    src = x[:,0]*len(tuples(q,k-1))+unordered(q,k-1)[encode(x[:,1:],q)]
    extra=tuples(24,4-k)
    dst=(np.arange(24)[:,None]*24**(4-k)+encode(extra,24)[None,:]).ravel()
    labels = unordered(24,5-k)[dst]
    sort = np.argsort(labels,kind='stable')
    groups = np.flatnonzero(np.r_[True,np.diff(labels[sort])!=0])
    return src, sort, groups


def transform(X,A,B,p):
    # Substitute the same linear map in four variables, retaining monomials
    # in sorted order. X encodes coefficients, not orbit averages.
    q,h=len(A),len(B)
    assert q<=23 and h<=14 and max(height(A),height(B))<=81
    X=np.bincount(fold(q,h),weights=X.ravel()).reshape(-1,1,h)
    X=reduce(X,p)
    A=A.T.astype(float)
    for k in range(4,0,-1):
        src,sort,groups=stage(q,k)
        m,n=len(tuples(q,k-1)),len(tuples(24,4-k))
        temp=np.zeros((q*m,n,h))
        temp[src]=X
        Y=(A @ temp.reshape(q,-1)).reshape(24,m,n,h)
        Y=Y.transpose(0,2,1,3).reshape(24*n,m,h)
        X=reduce(np.add.reduceat(Y[sort],groups,axis=0),p).transpose(1,0,2)
    return reduce(X[0] @ B.astype(float),p)


def residues(p, maps, D, eq, prep, nu):
    acc={f:np.zeros(1+int(o.max())) for f,o in maps.items()}
    def add(f,Y):
        a=np.bincount(maps[f],weights=Y.ravel())
        acc[f]=reduce(acc[f]+a,p)
    # Objective and trace on sorted words with multinomial weight.
    sw=(3,1,2,0)
    def traces(n,perm):
        return np.array([int((a[:,perm]==b).all(axis=1).sum()) for a,b in pairs(n,4)])
    for objective in (True,False):
        x=traces(3,PERM[0])
        if objective:
            x=T.denominator*x-T.numerator*traces(3,sw)
            y=traces(2,sw)
            scale=D//(T.denominator**4*L)
        else:
            y=traces(2,PERM[0])
            scale=-nu.numerator*(D//(nu.denominator*L))
        Y=np.bincount(unordered(24,4)).astype(float)
        for col in tuples(24,4).T:
            Y=reduce(Y*x[col],p)
        add('31',reduce(reduce(Y[:,None]*y,p)*(scale%p),p))
    for f,s,w,den,A,B in eq:
        X=reduce((w%p).astype(float)*((-s*(D//den))%p),p)
        add(f,transform(X,A,B,p))
    for specs,blocks in prep:
        tensors=[np.zeros((23,23,23,23,14)) for _ in specs]
        for b in blocks:
            d=b['shape']
            n=prod(d)
            W=(b['W']%p).astype(float)
            Z=(b['Zint']%p).astype(float)
            WZ=reduce(W @ Z,p)
            WZ=reduce(WZ*((-D//denom(b))%p),p)
            W=W.reshape(-1,n,len(Z))
            WZ=WZ.reshape(W.shape)
            for X,(i,j,f,A,B) in zip(tensors,specs):
                R=reduce(WZ[i] @ W[j].T,p)
                R=R.reshape(d+d).transpose(0,5,1,6,2,7,3,8,4,9)
                X[b['slice']] += (1 if i==j else 2)*R.reshape(tuple(a*a for a in d))
        for X,(_,_,f,A,B) in zip(tensors,specs):
            add(f,transform(X,A,B,p))
        del X, tensors
    return {f:v.astype(np.int64).astype(object) for f,v in acc.items()}


def check(output='four.json'):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    c=data()
    nu=Q(c['nu'])
    assert len(c['blocks'])==4893 and len(c['eq_groups'])==8 and nu>0
    log('Read',HASH,'nu =',nu)
    maps={f:orbit_map(f) for f in FAM}
    counts={f:int(m.max())+1 for f,m in maps.items()}
    log('Orbits',counts)
    assert counts=={'31':6892,'13':6892,'22':14837,'40':683,'04':683}
    D,H,eq,prep=prepare(c)
    log('PSD, incidence and equality tests passed. Height bits',H.bit_length())
    mod=1
    p=MAXP
    crt={f:np.zeros(n,dtype=object) for f,n in counts.items()}
    moduli=[]
    while mod<=2*H:
        p-=1
        if gcd(mod,p)>1:
            continue
        moduli.append(p)
        values=residues(p,maps,D,eq,prep,nu)
        for f,v in values.items():
            crt[f] += mod * (((v-crt[f])*pow(mod,-1,p))%p)
        mod*=p
        log('Modulus',p,'cumulative bits',mod.bit_length())
    norms={}
    for f,v in crt.items():
        v=np.minimum(v,mod-v)
        assert max(v)<=H
        norms[f]=Q(int(v.sum()),D)
        log(f,'orbit L1',float(norms[f]))
    assert gram(3)==(23,Q(131,1440)) and gram(2)==(14,Q(31,180))
    K=gram(3)[1]**4 * gram(2)[1]
    cost=K*L*sum(norms.values())
    margin=nu-cost
    log('Residual cost',float(cost), 'margin',float(margin))
    assert margin>=Q(114808,10**10)
    result={'certificate_sha256':HASH, 't':str(T),'nu':str(nu),'orbits':counts,
            'blocks':len(c['blocks']),'residual_L1':{f:str(v) for f,v in norms.items()},
            'L':L,'K':str(K),'cost':str(cost),'half_norm_squared_margin':str(margin),
            'unit_norm_squared_margin':str(2*margin),'D':str(D),'H':str(H),'moduli':moduli}
    (BASE/output).write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    log('FOUR-COPY CERTIFICATE PASS')


if __name__=='__main__':
    check()
