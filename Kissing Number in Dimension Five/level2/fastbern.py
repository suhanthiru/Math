"""Independent, accelerated exact proof of the local three-point bounds.

Build the polynomial and tensor controls using spherex.py. Bound each
control upwards after common positive scaling. Subdivision in Rust
rounds each midpoint upwards, with multiplication in i128 for ratios.
"""
from spherex import *
from ctypes import CDLL,c_int32,c_int64,c_size_t,POINTER
def upward(A,n):
    x=list(map(int,A.entries()))
    b=max(0,max(map(abs,x)).bit_length()-58)
    y=[-((-u)>>b) for u in x]
    need=1<<b
    check(all((v-1)*need<u<=v*need and abs(v)<=1<<58 for u,v in zip(x,y)),'upper control')
    check(len(y)==n**3,'size')
    return (c_int64*len(y))(*y)
def proof(file):
    t=time.monotonic()
    S,N,m,F,a=validate(file)
    print('file',file,'SHA-256',hashlib.sha256(Path(file).read_bytes()).hexdigest(),flush=True)
    P=build(S,N,m,F,a)
    d=max(2,max(map(max,P)));n=d+1
    det={(0,0,0):1,(1,1,1):2,(2,0,0):-1,(0,2,0):-1,(0,0,2):-1}
    check(all(P.get(j)==c for r,c in P.items() for j in permutations(r)),'S3')
    T=transform(d,S)
    G=upward(first(P,d,T),n);D=upward(first(det,d,T),n)
    lib=CDLL(str(ROOT/'scratch'/('bernstein.dll' if sys.platform=='win32' else 'bernstein.so')))
    go=lib.subdivision
    go.argtypes=[c_size_t,POINTER(c_int64),POINTER(c_int64),c_size_t,POINTER(c_size_t)]
    go.restype=c_int32
    out=(c_size_t*9)()
    print('degree',d,'preparation time',round(time.monotonic()-t,2),flush=True)
    status=go(n,G,D,50000,out)
    print('statistics',list(out),flush=True)
    check(status==1 and out[0]+1==sum(out[1:5]),'failed subdivision')
    print('PASS strict excluding',N,'dimension',m,'cutoff',S,'elapsed',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]:proof(f)
