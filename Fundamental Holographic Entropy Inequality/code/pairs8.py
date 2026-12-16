"""Optional exhaustive check of all local problems on two T8 words and pins.

The doubled labels guide the first choice only. No assumption that the
same assignment works on different pairs enters the local test.
"""
import sys,os,ctypes as ct,gzip,json,time,argparse
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from encode import vertices,terms
from verify_t8 import Q,L,R,PARTIES,pin,check,enumerate_words

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lib',required=True)
    ap.add_argument('--seconds',type=int,default=2400)
    ap.add_argument('--prefix',type=int,default=0,help='partial timing test only')
    args=ap.parse_args()
    check(sys.byteorder=='little' and ct.sizeof(ct.c_int)==4 and ct.sizeof(ct.c_void_p)==8,'platform')
    start=time.monotonic()
    f=ct.CDLL(str(Path(args.lib).resolve())).allpairs
    x=np.asarray(enumerate_words(),dtype=np.uint64)
    check(len(x)==820608,'word count')
    if args.prefix:x=x[:args.prefix]
    X=np.zeros(len(x),np.uint64)
    b=0
    for j,(_,a) in enumerate(L):
        X|=((x>>j)&1)*(((1<<a)-1)<<b);b+=a
    check(b==38 and np.all(X[1:]>X[:-1]),'unit word expansion')
    Y=[];Y2=[]
    for y in vertices(terms(Q)[2],'unit'):
        u=0;p=0;double=0
        for r,(_,b) in zip(y,R,strict=True):
            check(0<=r<=b,'candidate')
            u|=((1<<r)-1)<<p
            double|=((1<<(2*r))-1)<<(2*p)
            p+=b
        Y.append(u);Y2.append((double&((1<<64)-1),double>>64))
    check(len(Y)==len(set(Y))==10435 and max(Y)<1<<50,'label enumeration')
    T=np.zeros((len(x),16),np.uint8)
    with gzip.open('certificates/T8.bits.gz','rb') as source:
        m=json.loads(source.readline())
        check(m['vector']==Q and m['k']==2,'guide')
        T[:,:13]=np.frombuffer(source.read(13*len(x)),np.uint8).reshape(-1,13)
    vals=[X,np.array(Y,np.uint64),T.view(np.uint64),np.array(Y2,np.uint64),
          *[np.array([pin(side,t,1) for t in PARTIES],np.uint64) for side in (L,R)]]
    out=np.zeros(5,np.uint64);vals.append(out)
    check(all(a.flags.c_contiguous for a in vals),'contiguous input')
    rc=f(len(x),len(Y),*(ct.c_void_p(a.ctypes.data) for a in vals),args.seconds)
    if rc:
        raise RuntimeError(('No conclusion from this run',rc,out.tolist()))
    count=len(x)*(len(x)-1)//2
    check(int(out[0])==count,'pair count')
    print('Checked',len(x),'words and',count,'pairs.',int(out[1]),'used a second choice.',round(time.monotonic()-start,2),'s')
if __name__=='__main__':main()
