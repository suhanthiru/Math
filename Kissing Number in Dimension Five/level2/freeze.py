"""Quantize a numerical change to the level-2 certificate.

All affine errors are accumulated as exact integers. Each refinement
proposes an integer correction, using the metric at the original point.
The verifier reconstructs the resulting polynomials from scratch.
"""
from flow import *
from fractions import Fraction as F
import gzip,hashlib

class ExactMap:
    def __init__(self,d,p):
        data=np.load(SAVE/('directions'+str(d)+'.npz'))
        self.m=int(data['m'])
        self.row=data['row']
        self.val=data['val']
        self.wide=sorted((int(i),x) for i,x in json.loads(str(data['wide'])).items())
        self.pointers=data['ptr'].tolist(); self.p=p
        self.blocks=json.loads(str(data['blocks']))
        L=lcm(*(b[-1] for b in self.blocks));self.D=L<<p
        self.coeff=[]
        for key,ids,w,t,den in self.blocks:
            cols=direction_indices(ids,w,t).shape[1]
            self.coeff.extend([L//den]*cols)
        must(len(self.coeff)+1==len(self.pointers),'order')
    def evaluate(self,x):
        Y=[0]*self.m
        ptr=self.pointers
        # Only convert a bounded window to native integers at a time.
        # Some direction maps have well over 100 million nonzeros.
        wi=0
        i0=0
        while i0<len(x):
            a=ptr[i0]
            i1=i0+1
            while i1<len(x) and ptr[i1+1]-a<800000:
                i1+=1
            b=ptr[i1]
            r=self.row[a:b].tolist()
            c=self.val[a:b].tolist()
            while wi<len(self.wide) and self.wide[wi][0]<b:
                k,v=self.wide[wi];wi+=1
                c[k-a]=v
            for i in range(i0,i1):
                if x[i]:
                    q=self.coeff[i]*x[i]
                    for j in range(ptr[i]-a,ptr[i+1]-a):Y[r[j]]+=q*c[j]
            i0=i1
            del r,c
        must(wi==len(self.wide),'wide entries')
        return Y
    def store(self,x,target,value):
        idx=0;pieces={}
        for key,ids,w,t,den in self.blocks:
            i,j=direction_indices(ids,w,t)
            rows=[]
            for a,b in zip(i,j):
                h=x[idx]
                if h:rows.append([ids[a],ids[b],h])
                idx+=1
            if rows:pieces[key]=rows
        must(idx==len(x),'positions')
        obj={'bits':self.p,'changes':pieces,'upper':str(value)}
        raw=json.dumps(obj,separators=(',',':'),sort_keys=True).encode('ascii')
        announce(target,'uncompressed',len(raw),'hash',hashlib.sha256(raw).hexdigest())
        Path(target).write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))

def quantize(x,p):
    return [round(float(v)*2.**p) for v in x]

def factor(P):
    Gram=np.zeros((P.m,P.m))
    for S in P.sectors:
        A=S.constraints()
        Gram[S.bounds,S.bounds]+=A@A.T
    return la.cho_factor(Gram)
def refine(P,G,err):
    rhs=np.empty(P.m)
    for S in P.sectors[1:]:
        piv,U,scale=S.whiten
        rhs[S.bounds]=la.solve_triangular(U.T,(-err[S.bounds]/scale)[piv],lower=True)
    z=la.cho_solve(G,rhs)
    dx=np.empty(P.n)
    for S in P.sectors:
        local=S.constraints().T@z[S.bounds]
        for b in S.blocks:
            T=b.U@b.unpack(local[b.sl])@b.U.T
            dx[S.sl][b.rawsl]=T[b.ri,b.rj]
    return dx,np.sqrt(z@rhs)
def pd_hint(P,x):
    smallest=(1.,None);largest=1.
    for S in P.sectors:
        for b in S.blocks:
            d=np.zeros((b.dim,b.dim))
            d[b.ri,b.rj]=d[b.rj,b.ri]=x[S.sl][b.rawsl]
            a=la.solve_triangular(b.U,d,lower=False)
            r=la.solve_triangular(b.U,a.T,lower=False)
            e=la.eigvalsh((r+r.T)/2)+1
            if e[0]<smallest[0]:smallest=e[0],b.key
            largest=max(largest,e[-1])
    announce('diagnostic relative min/max',smallest,largest)
    return smallest[0]
def run(o):
    a=np.load(SAVE/(o.name+'.npz'))
    d=int(a['d']);p=o.bits
    P=Program(d,int(a['tile']) if 'tile' in a else 0);P.x[:]=a['x']*(1-o.blend)
    T=ExactMap(d,p)
    announce('starting ratio',P.value())
    G=factor(P)
    x=quantize(P.x,p)
    for j in range(12):
        y=T.evaluate(x)
        err=sum(abs(v) for v in y[2:])
        announce('affine error',j,err/T.D)
        if err*10**o.target<T.D:break
        v=np.array([u/T.D for u in y[2:2+P.m]])
        dx,h=refine(P,G,v)
        announce('proposed change, relative norm',h)
        x=[a+b for a,b in zip(x,quantize(dx,p))]
    must(err*10**o.target<T.D,'refinement failed')
    P.x[:]=[h/(1<<p) for h in x]
    pd_hint(P,P.x)
    value,eta,_err,M,S=P.value()
    announce('proposal',value,eta,M,S)
    # A convenient decimal ceiling. Both independent replays must check it.
    upper=F(int(value*1.e9)+3,10**9)
    T.store(x,SAVE/(o.name+'.json.gz'),upper)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('name')
    parser.add_argument('--bits',type=int,default=210)
    parser.add_argument('--target',type=int,default=28)
    parser.add_argument('--blend',type=float,default=.00001)
    run(parser.parse_args())
