"""Integer comparison for the qubit-purity defect on Tomar's three-copy certificate."""
from wedge_bound import *


def mixed(data,n,pt):
    if n==2:
        return {s:np.array(A,dtype=object) for s,A in data['aux'].items()
                if s.startswith('A|'+','.join(map(str,pt))+'|')}
    out={}
    for (f,lam,mu),(keys,C) in data['diagrams'][4,pt].items():
        if len(lam)+len(mu)>n:continue
        A=np.zeros((n**4,len(keys)),dtype=object)
        for k,(pairs,top,bottom) in enumerate(keys):
            for ind in product(range(n),repeat=f):
                ix=sum(n**(3-i)*(value%n) for i,value in top+bottom)
                ix+=sum((n**(3-i)+n**(3-j))*v for (i,j),v in zip(pairs,ind,strict=True))
                A[ix,k]=1
        lab=lambda p:''.join(map(str,p)) or 'e'
        out['S|'+','.join(map(str,pt))+'|f%d_%s_%s'%(f,lab(lam),lab(mu))]=A@np.array(C,dtype=object)
    return out


def mixedrep(data,n,pt=(2,)):
    D=mixed(data,n,pt) if pt else modules(data,n)
    dims3={'f0_3_1':24,'f0_21_1':15,'f1_2_e':6,'f1_11_e':3,
           'f0_2_2':27,'f0_2_11':10,'f0_11_2':10,'f1_1_1':8,'f2_e_e':1}
    dims2={'f0_3_1':5,'f1_2_e':3,'f1_11_e':1,'f0_2_2':5,'f1_1_1':3,'f2_e_e':1}
    dims3.update({'f0_4_e':15,'f0_31_e':15,'f0_22_e':6,'f0_211_e':3})
    dims2.update({'f0_4_e':5,'f0_31_e':3,'f0_22_e':1})
    dim={k:(dims2 if n==2 else dims3)[k.split('|')[-1]] for k in D}
    gram={k:J.T@J for k,J in D.items()}
    R={k:{} for k in D}
    for p in permutations(range(4)):
        P=np.eye(n**4,dtype=int).reshape((n,)*8).transpose(tuple(p)+(4,5,6,7))
        for i in pt:P=P.swapaxes(i,i+4)
        P=P.reshape(n**4,n**4)
        tr=0
        for k,J in D.items():
            Y=P@J
            M=matrix(gram[k]).inv()*matrix(J.T@Y)
            assert all(x.q==1 for x in M.entries())
            A=np.array([int(x.p) for x in M.entries()],dtype=object).reshape(J.shape[1],-1)
            assert np.array_equal(J@A,Y)
            tr+=dim[k]*np.trace(A)
            R[k][p]=A
        assert tr==np.trace(P),(tr,np.trace(P))
    return R,dim,gram


def multipliers(data,R,row):
    rows=[row] if isinstance(row,str) else row
    Z=defaultdict(list)
    types=[t for t in data['types'] if t['rows']==rows]
    exp=max(t['Zexp'] for t in types)
    for t in types:
        assert t['kind']==('src' if len(rows)==1 else 'gram')
        names=t['modules']
        dims=[len(next(iter(R[k].values()))) for k in names]
        A=np.array(t['W'],dtype=object).reshape([len(rows)]+dims+[-1])
        U=np.array(t['Znum'],dtype=object).reshape(t['r'],t['r'])*(1<<(exp-t['Zexp']))
        assert weakpsd(U)
        for p in G:
            label=tuple(names[i] for i in p)+tuple(names[3:])
            W=A.transpose((0,)+tuple(i+1 for i in p)+(4,5)).reshape((-1,t['r']))
            Z[label].append((W,U))
    return Z,exp


def verify(c,diagnose=False):
    data=load()
    S,d,g=mixedrep(data,3)
    Q,e,h=mixedrep(data,2)
    R={**S,**Q}
    dim={**d,**e}
    gram={**g,**h}
    Z,exp=multipliers(data,R,'a a b* b')
    I=(0,1,2,3)
    swap=(1,0,2,3)
    cup=(0,1,3,2)
    n=0
    minrat=1.e20
    for xyz in combinations_with_replacement(S,3):
        for q in Q:
            label=xyz+(q,)
            if any(not np.any(R[k][cup]) for k in xyz):continue
            H=tensor([R[k][I] for k in label])+tensor([R[k][swap] for k in label])
            T=tensor([R[k][cup] for k in xyz]+[2*R[q][I]-R[q][cup]])
            if not np.any(H@T):continue
            n+=1
            D=prod(dim[k] for k in label)
            A=tensor([gram[k] for k in label])
            assert np.array_equal(A@H,H.T@A) and np.array_equal(A@T,T.T@A)
            assert np.array_equal(H@T,T@H)
            B=A@H
            M=sum((B@W)@U@(B@W).T for W,U in Z[label])
            L=M*(54**4*1023)
            N=(B@T@H)*(1024*6*D*(1<<exp))
            if diagnose:
                try:r=ratio(L,N)
                except Exception:
                    print('support failure',label,rank(L),rank(L+N),flush=True);continue
                print('ratio',label,r,flush=True)
                minrat=min(minrat,r)
            assert weakpsd(L*c.denominator-N*c.numerator),label
    print('nonzero target tuples',n,flush=True)
    if diagnose:print('smallest estimated ratio',minrat,flush=True)
    else:
        assert n==8
        print('verified exact constant',c,flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('c',nargs='?',default='1/26000')
    p.add_argument('--diagnose',action='store_true')
    x=p.parse_args()
    verify(Fraction(x.c),x.diagnose)
