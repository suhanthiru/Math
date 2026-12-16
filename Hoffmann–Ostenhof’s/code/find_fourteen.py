"""Discovery script for the length-14 certificate. Requires NumPy and SciPy.

The basis is computed by exact elimination over the rationals.
The separating functions are found by linear programming. All
certificates are validated by fourteen.py independently of the solver.
"""
from math import gcd
import json
from fourteen import (SCALE, FILE, need, dot, at0, words, canon,
                      masks, strings, cubes, verify_basis, lattice, ranks,
                      goals, constraint, candidates, verify)

def basis():
    W=sorted(set(map(canon,words())))
    ix={w:j for j,w in enumerate(W)}
    p=len(ix); data={};pairs={}
    for w in words():
        m,s=at0(w)
        if m not in data:data[m]=[0]*(p+6)
        i=ix[canon(w)]
        data[m][i]+=s
        if m.bit_count()==2:
            k=m.bit_length()-1
            pairs[min(k,14-k)]=i
    for j in range(6):
        v=[0]*(p+6)
        v[pairs[j+2]]=1;v[p+j]=SCALE
        data[-1-j]=v
    P={}
    for row in data.values():
        for j in range(p):
            if not row[j]:continue
            if j not in P:P[j]=row;break
            a=P[j][j];b=row[j];d=gcd(a,b)
            row=[(a//d)*x-(b//d)*y for x,y in zip(row,P[j])]
            d=gcd(*row)
            if d>1:row=[x//d for x in row]
        else:need(not any(row))
    Z=[[0]*6 for w in W]
    for j in reversed(range(p)):
        v=P[j]
        for k in range(6):
            x=v[p+k]-sum(v[i]*Z[i][k] for i in range(j+1,p))
            need(x%v[j]==0)
            Z[j][k]=x//v[j]
    return dict(zip(W,Z))

def blocks(H):
    import numpy as np
    out=[]
    for m in masks():
        h=[H[w]for w in strings(m)]; c=cubes(m.count('1'))
        x=np.zeros((len(c),len(h)))
        for j,g in enumerate(c):x[j,list(g)]=1
        out.append((m,h,x))
    return out

def rounded(w,scale,model):
    # Round and fix small negative cube sums by a constant shift.
    res={};j=0
    for m,h,x in model:
        f=[round(float(v)*scale)for v in w[j:j+len(h)]]
        j+=len(h)
        t=max([0]+[-(sum(f[u]for u in g)//len(g))for g in cubes(m.count('1'))])
        f=[v+t for v in f]
        if any(f):res[m]=f
    return res

def bounds(H,model):
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog
    Y=np.vstack([np.array(h)/SCALE for _,h,_ in model])
    A=sp.vstack([sp.csr_matrix(Y.T),-sp.block_diag([x for _,_,x in model])]).tocsr()
    C=sp.hstack([A,-A]).tocsr()
    k=Y.shape[0]
    out={}
    for tag,b in goals().items():
        t=np.zeros(A.shape[0]);t[:6]=np.array(b)/92702-.0001
        sol=linprog(np.ones(2*k),A_ub=C,b_ub=t,method='highs')
        need(sol.success,tag,sol.message)
        z=sol.x[:k]-sol.x[k:]
        for a in range(6):
            scale=92702*10**a
            w=rounded(z,scale,model)
            u=constraint(H,w)
            if all(x<=SCALE*(10**a)*y for x,y in zip(u,b)):break
        else:raise RuntimeError('insufficient margin')
        out[tag]={'scale':SCALE*10**a,'weights':w}
        print('bound',tag,len(w),'masks',a,flush=True)
    return out

def exclusions(H,model,limit=2):
    import numpy as np
    from scipy.optimize import linprog
    out=[];linear=[]
    for r in range(1,limit+1):
        for z in candidates(H,r):
            if any(dot(a,z)<0 for a in linear):continue
            for m,h,x in model:
                c=[dot(y,z)//SCALE for y in h]
                s=linprog(c,A_ub=-x,b_ub=np.zeros(len(x)),bounds=(-1,1),method='highs')
                need(s.success)
                if s.fun>=-1e-7:continue
                for scale in (1,2,4,6,12,60,1000,1000000):
                    w=rounded(s.x,scale,[(m,h,x)])
                    a=constraint(H,w)
                    if dot(a,z)<0:break
                else:raise ValueError('bad rounding')
                print('exclusion',z,m,flush=True)
                out.append(w);linear.append(a);break
            else:print('survivor',z,flush=True)
    return out

def main():
    H=basis(); verify_basis(H);lattice(H);ranks()
    model=blocks(H)
    data=dict(basis=H,bounds=bounds(H,model),exclusions=exclusions(H,model))
    FILE.write_bytes((json.dumps(data,separators=(',',':'))+'\n').encode('ascii'))
    verify()
if __name__=='__main__':main()
