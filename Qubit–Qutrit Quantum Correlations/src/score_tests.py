"""What fraction of the crossed metric residual is seen by an odd test
against the difference of the matched and the crossed bias scores?
Exploratory float calculations on two previously saved searches.
"""
from single import dirF
from coherence_relax import *
nodes,weights=np.polynomial.legendre.leggauss(48)
nodes=(nodes+1)/2;weights=weights/2
def measured(row):
    if 'B' in row:
        B=np.array(row['B']);H=np.array(row['H'])
        A=dirF(row['t'])
        A-=np.eye(3)*np.vdot(B,A)
        F=H.trace()*np.eye(3)+A*np.vdot(A,H)/np.vdot(B,A@A)
        x=np.array(row['x'])[[0,1,1]]
        z=np.array(row['z'])[[0,1,1]]
    else:
        v=np.array(row['v'])
        n=row['n']
        W=unpack(v,2*n).reshape(2,n,n+1)[:,:,:n]
        P,Q=(W@adj(W)+1.e-11*np.eye(n))/(np.vdot(W,W).real+2.e-11*n)
        B=P+Q;H=P-Q
        R=Rm(n,row['c'])
        F=(R*(red(H,R)/red(B,R)))@adj(R)
        x=np.array(row['x'])
        z=np.array(row['z'])+1j*np.array(row['im'])
        z=z*np.exp(-1j*np.angle(B.diagonal()@z))
    return B,H,F,x,z

def test(B,H,F,x,z,L):
    D=F-np.diag(x)
    X=np.diag(x)
    w=z[None,:]/(1.-(nodes[:,None]*x)**2)
    M=weights*nodes**2
    energy=(B@(D@D)).trace().real
    scores=(D@(H-B@X)).diagonal().real
    exact=(D@B@D).diagonal().real
    W=np.sum(M[:,None]*w,axis=0).real
    P,Q=(B+H)/2,(B-H)/2
    a,R=eig(P);b,S=eig(Q)
    inv=1./(a[:,None]+b)
    U,P0=eig(B)
    norm=np.sum(abs(adj(P0)@(H-(B@F+F@B)/2)@P0)**2*2/(U[:,None]+U))
    out={}
    def setm(name,q):out[name]=np.real(q)
    setm('residual-proj',(M@abs(w@scores)**2)/energy)
    C=D@np.diag(W)-np.diag(W)@D
    cost=exact@(W*W)+np.trace(B@C@adj(C)).real/2
    if (W@(exact-scores))**2>cost*L+1.e-11:raise ArithmeticError('bound')
    setm('combined',(W@exact)**2/(energy/3+cost))
    setm('loss',L)
    setm('symmetric',norm)
    setm('column',sum(M@abs(w)**2*exact))
    XX=P[None,:,:]*(w*(1-x))[:,None,:]-Q[None,:,:]*(w*(1+x))[:,:,None]
    Y=adj(R)@XX@S
    setm('all-odd',M@np.sum(abs(Y)**2*inv,axis=(1,2)))
    setm('simple-odd',np.sum(abs(np.einsum('k,kij->ij',M,Y))**2*inv)*3)
    Z=adj(P0)@((XX+adj(XX))/2)@P0
    setm('hermitian-odd',M@np.sum(abs(Z)**2*2/(U[:,None]+U),axis=(1,2)))
    setm('mean-bias',energy*(B.diagonal().real@z.real)**2/3)
    return out

def summary(rows):
    stats=[]
    for r in rows:
        B,H,F,x,z=measured(r)
        result=test(B,H,F,x,z,r['loss'])
        sc=-r['cost']
        if result['all-odd']>r['residual']+1.e-10:raise ArithmeticError('odd bound')
        for k in list(result):
            result[k]=(result[k]+(0 if k in ('combined','loss','symmetric') else r['loss']))/sc
        stats.append(result)
    print(len(stats),'rows')
    for k in stats[0]:
        p=[x[k] for x in stats]
        print(k,'minimum/median',*np.round([min(p),np.median(p)],5),'failures',sum(z<1 for z in p))
if __name__=='__main__':
    for name in ['single','coherence-ratios']:
        rows=[r for r in map(json.loads,open('results/'+name+'.jsonl')) if r.get('n',3)==3 and r.get('ratio')]
        print(name)
        summary(rows)
