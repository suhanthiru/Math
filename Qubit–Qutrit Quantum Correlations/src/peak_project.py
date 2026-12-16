"""Rationalize the sparse quartic Fisher certificate. Use low-fill
pivots with exact integer back-substitution, independent of the SDP.
"""
from peak_gram import *
from pathlib import Path
def unpack(x,sizes):
    l=0
    out=[]
    for j in sizes:
        X=np.zeros((j,j),dtype=object)
        n=l+j*(j+1)//2
        X[np.triu_indices(j)]=x[l:n]
        out.append(X+np.triu(X,1).T)
        l=n
    if l!=len(x):raise ArithmeticError('length')
    return out
def solve(T,b):
    # Forward elimination with a shortest sparse row, choosing a
    # pivot that affects the fewest equations (Markowitz criterion).
    m,n=T.shape
    r=[{int(j):Fr(int(v)) for j,v in zip(T.indices[k:l],T.data[k:l]) if v} for k,l in zip(T.indptr,T.indptr[1:])]
    c=[set() for _ in range(n)]
    for i,z in enumerate(r):
        for j in z:c[j].add(i)
    b=[Fr(int(x)) for x in b]
    seq=[]
    todo=set(range(m))
    while todo:
        i=min(todo,key=lambda i:(len(r[i]),i))
        todo.remove(i)
        R=r[i]
        if not R:
            if b[i]:raise ArithmeticError(('inconsistent',i,b[i]))
            continue
        j=min(R,key=lambda j:(len(c[j]),abs(R[j]),j))
        seq.append((i,j))
        for k in R:c[k].remove(i)
        for h in list(c[j]):
            z=r[h]
            f=z[j]/R[j]
            b[h]-=f*b[i]
            for k,t in R.items():
                y=z.get(k,0)-f*t
                if y:
                    z[k]=y;c[k].add(h)
                elif k in z:
                    del z[k];c[k].remove(h)
    x=[Fr(0)]*n
    for i,j in reversed(seq):
        x[j]=(b[i]-sum(x[k]*t for k,t in r[i].items()))/r[i][j]
    print('rank',len(seq),'of',m,flush=True)
    return x
def project(file,k,prec,output,second,cone=False):
    Z=np.load(file)
    p=Fr(*map(int,Z['major']))
    T,b,S=system(p,second,cone)
    div=prec*k.denominator
    iv=np.rint(div*Z['x']).astype(np.int64)
    y=prec*(k.denominator*b[0]+k.numerator*b[1])
    u=solve(T,y-T@iv)
    g=math.lcm(*(q.denominator for q in u))
    d=g*div
    v=[int(z)*g+int(q*g) for z,q in zip(iv,u)]
    c=math.gcd(d,*v)
    V=unpack([x//c for x in v],S)
    eig=[np.linalg.eigvalsh(H.astype(float))[0]/(d//c) for H in V]
    print('denominator',d//c,'min eigenvalues',eig,flush=True)
    if min(eig)<=0:raise ArithmeticError('not definite')
    out=dict(peak=str(p),cost=str(k),second=second,h=d//c,blocks=[A.tolist() for A in V])
    if cone:
        if second:raise ValueError('invalid cone variant')
        out['cone']=out.pop('peak')
        out.pop('second')
    Path(output).write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
if __name__=='__main__':
    p0=argparse.ArgumentParser()
    p0.add_argument('file')
    p0.add_argument('--cost',default='7/2')
    p0.add_argument('--out',default='tmp/peak.json')
    p0.add_argument('--prec',type=int,default=1000000)
    p0.add_argument('--second',action='store_true')
    p0.add_argument('--cone',action='store_true')
    x0=p0.parse_args()
    project(x0.file,Fr(x0.cost),x0.prec,x0.out,x0.second,x0.cone)
