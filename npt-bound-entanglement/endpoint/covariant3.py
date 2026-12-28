"""Mixed-sector comparison of two further covariants at three copies."""
from imbalance import *


def compare(mode,c,diagnose=False):
    data=load()
    if mode=='corr':
        pt=(3,)
        row=['a a b a*','b b a b*']
    else:
        pt=()
        row='a a a b'
    S,d,g=mixedrep(data,3,pt)
    Q,e,h=mixedrep(data,2,pt)
    R={**S,**Q}
    dim={**d,**e}
    gram={**g,**h}
    Z,exp=multipliers(data,R,row)
    I=(0,1,2,3)
    swap=(1,0,2,3)
    pair=(0,1,3,2)
    cup=(0,3,2,1)
    reverse=(2,1,0,3)
    n=0
    minrat=1.e20
    failures=0
    for xyz in combinations_with_replacement(S,3):
        for q in Q:
            label=xyz+(q,)
            if mode=='corr':
                if sum(not np.any(R[k][cup]) for k in xyz)>1:continue
                P=2*R[q][I]-R[q][cup]
                if not np.any(P):continue
                C=sum(tensor([R[k][I if i==j else cup] for j,k in enumerate(xyz)]+[P]) for i in range(3))
                if not np.any(C):continue
                V=tensor([R[k][reverse] for k in label])
                assert np.array_equal(V@C,C@V)
                T=np.block([[C,-C@V],[-C@V,C]])
                R0=np.kron(np.array([[1,0],[0,0]],dtype=object),tensor([R[k][cup] for k in xyz]+[P]))
                Z0=tensor([R[k][cup] for k in label])
                R0+=np.block([[Z0,-Z0@V],[-Z0@V,Z0]])
                H=np.kron(np.eye(2,dtype=object),
                          tensor([R[k][I] for k in label])+tensor([R[k][swap] for k in label]))
                A=np.kron(np.eye(2,dtype=object),tensor([gram[k] for k in label]))
            else:
                if any(not np.any(R[k][I]-R[k][pair]) for k in xyz):continue
                T=tensor([R[k][I]-R[k][pair] for k in xyz]+[R[q][I]+R[q][pair]])
                H=sum(tensor([R[k][p+(3,)] for k in label]) for p in G)
                A=tensor([gram[k] for k in label])
            B=A@H
            N=B@T@H
            if not np.any(N):continue
            n+=1
            D=prod(dim[k] for k in label)
            assert np.array_equal(A@H,H.T@A) and np.array_equal(A@T,T.T@A)
            M=sum(((B@W)@U@(B@W).T for W,U in Z[label]),np.zeros_like(A))
            L=M*(54**4*1023)
            N=N*(1024*6*D*(1<<exp))
            if mode=='corr':L=L+(B@R0@H)*(1024*6*D*(1<<exp))
            if diagnose:
                try:r=ratio(L,N)
                except Exception:
                    print('support failure',label,rank(L),rank(L+N),flush=True)
                    failures+=1
                    continue
                if r<minrat:
                    print('ratio',label,r,flush=True)
                    minrat=r
            assert weakpsd(L*c.denominator-N*c.numerator),label
    print(mode,'nonzero target tuples',n,flush=True)
    if diagnose:print('smallest estimated ratio',minrat,'failures',failures,flush=True)
    else:
        assert n=={'wedge':26,'corr':30}[mode]
        print('verified exact constant',c,flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['corr','wedge'])
    p.add_argument('c',nargs='?')
    p.add_argument('--diagnose',action='store_true')
    x=p.parse_args()
    compare(x.mode,Fraction(x.c or ('1/5000' if x.mode=='wedge' else '1/17000')),x.diagnose)
