"""Verify a rational move on the level-2 certificate.

'full' recomputes every polynomial, using only the data files. 'quick'
uses Rust integer multiplication for the largest SOS products. 'difference'
is conditional on the separately verified original residual bounds.
"""
import sys,gzip,json,hashlib,zipfile
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import tomar as t
from tomar import must,scalesum,norm1,timer,V,one,zero
from adjust import certify
from margin import bound
WITNESS={3:('sos3_1_1',30),4:('sos4_1_5',33)}

class Move:
    def __init__(self,file,tags):
        raw=gzip.decompress(Path(file).read_bytes())
        print('SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
        move=json.loads(raw)
        p=move['bits']
        must(type(p) is int and 1<=p<=256,'resolution')
        self.upper=F(move['upper'])
        self.moves={};self.change=0
        for tag,A in move['changes'].items():
            must(tag in tags or tag=='edge','matrix id')
            d={}
            for i,j,x in A:
                must(0<=i<=j and (i,j) not in d and all(type(h) is int for h in (i,j,x)),'coordinates')
                d[i,j]=x<<(256-p)
            if tag=='edge':
                must(set(d)=={(0,0)},'edge coordinate')
                self.change=d[0,0]
            else:self.moves[tag]=d
    def setup(self,z,tag,verify=True,diff=False):
        A=t.read_dense(z,tag)
        n=len(A)
        if diff:A=[[0]*n for _ in range(n)]
        for (i,j),x in self.moves.get(tag,{}).items():
            A[i][j]=A[j][i]=A[i][j]+x
        if not diff:
            for k,(s,p) in WITNESS.items():
                if tag==s:
                    [(e,g,L)]=list(t.polyfile(z,k,tag,t.square_weights(k)))
                    must(e*t.R.from_dict(L[0])**2==g*one(),'constant slot')
                    A[0][0]-=1<<(256-p)
            if verify:
                if n<58 or not t.precondition(A):t.positive_rows(A)
            for s,p in WITNESS.values():
                if tag==s:A[0][0]+=1<<(256-p)
        # No basis transformation is used in the new certificate.
        return A,1
    def delta(self,z,tag,verify=False):
        return self.setup(z,tag,False,True)
    def changes_sos(self,z,k):
        W=zero();den=1
        for tag in sorted(set(self.moves)|{s for s,p in WITNESS.values()}):
            if not tag.startswith('sos'+str(k)):continue
            A,_=self.setup(z,tag)
            # The comparison program uses the original matrices directly.
            # For this shortcut check that the published transform is trivial.
            T,_=t.read_map(z,tag,len(A))
            must(T is None,'nontrivial transform in difference')
            if tag not in self.moves:continue
            J=sorted({i for E in self.moves[tag] for i in E})
            C=[[self.moves[tag].get((min(i,j),max(i,j)),0) for i in J] for j in J]
            for e,d,L in t.polyfile(z,k,tag,t.square_weights(k)):
                must(len(L)==len(A),'consistency')
                p=t.sum_squares(C,[L[j] for j in J])
                W,den=scalesum(W,den,e*p,d)
            print('delta SOS',tag,'order',len(C),'from',len(A),timer(),flush=True)
        return W,den<<256

def weighted(k):
    # Inclusion-exclusion. The contributions on subsets of size <=2 vanish.
    E=list(combinations(range(k),2));G={(i,i):one() for i in range(k)}
    for (a,b),v in zip(E,V):G[a,b]=G[b,a]=v
    def total(S):
        Q=zero()
        for i,j in combinations(S,2):
            x=G[i,j]
            L=sum((G[i,r]-G[j,r] for r in S),start=zero())
            Q.iadd((1-2*x)*x**4*(3+4*x)**2*L**2)
        return Q
    P=total(range(k))
    if k==4:
        for S in combinations(range(k),3):P=P-total(S)
    return P

def fast(A,V):
    from tomar_alt import expand,matrix_bytes
    if len(A)<80:return t.sum_squares(A,V)
    return expand(A,V,matrix_bytes(A))

def run(file,mode='full'):
    must(mode in ('full','quick','difference','kernel'),'mode')
    with zipfile.ZipFile(t.DEFAULT) as z:
        p,tags=t.info(z)
        must(p==256,'bits')
        data=Move(file,tags)
        M,P,D=t.make_kernel(z,p,tags,reader=data.setup)
        must(P[1].is_constant(),'singleton')
        S=1-F(int(P[1].coeffs()[0]),D)
        must(M>0 and S>0,'objective and singleton')
        alpha=(1+F(1,10**14))/S
        value=alpha*M
        must(1-alpha*S==-F(1,10**14) and value<data.upper<44,'scale and objective')
        print('objective',value,float(value),'scale',float(alpha),flush=True)
        eta=alpha*F((1<<216)+data.change,1<<256)
        must(eta>0,'edge multiplier')
        print('edge coefficient',eta,float(eta),flush=True)
        for label,u,j in [('objective',value,12),('eta',eta,15)]:
            h=round(u*10**j)
            must(F(h-1,10**j)<u<F(h+1,10**j),'decimal rounding')
            print(label,'strictly between',h-1,'and',h+1,'denominator',10**j,flush=True)
        A=[F(0)]*21
        for e,c in P[2].terms():
            must(not any(e[1:]) and e[0]<=20,'pair degree')
            A[int(e[0])]+=F(int(c),D)
        certify(A)
        if mode=='kernel':return
        if mode=='difference':
            # Check the untransformed convention in the reference kernel.
            for tag in tags:
                if not tag.startswith('sos'):
                    A=t.read_dense(z,tag)
                    must(t.read_map(z,tag,len(A))[0] is None,'transform')
            _,P,D=t.make_kernel(z,p,tags,verify=False,reader=data.delta)
        for k in (3,4):
            if mode=='difference':
                W,Fden=data.changes_sos(z,k)
                prior=F(1,10**45)
            else:
                W,Fden=t.sos_part(z,k,p,tags,method=(fast if mode=='quick' and k==4 else t.sum_squares),reader=data.setup)
                prior=F(0)
            R,U=scalesum(P[k],D,W,Fden)
            R,U=scalesum(R,U,weighted(k)*data.change,1<<256)
            error=prior+F(norm1(R),U)
            print('union',k,'total residual budget',float(error),timer(),flush=True)
            must(error<F(1,10**22),'absolute error budget')
            slack=alpha*(F(1,1<<WITNESS[k][1])-error-bound(k)*F(1,1<<40))
            print('certified margin',float(slack),flush=True)
            must(slack>0,'uniform positivity',k)
        if mode=='difference':
            print('PASS perturbation given original domain and residual checks',flush=True)
        else:
            print('PASS augmented upper certificate',mode,'bound',data.upper,float(data.upper),timer(),flush=True)
if __name__=='__main__':run(*sys.argv[1:])
