"""Compare two exact affine certificates on [.547,.730]."""
from integer_euler import verify_pair,F,Path
from audit_euler import validate,ids
import hashlib
import contextlib,io
START=F(547,1000)
END=F(73,100)
MU=F(-411,100000)
def main():
    if not __debug__:raise RuntimeError('Assertions are required')
    base=Path(__file__).resolve().parent
    seq=[base/('euler-deep%d.npz'%i) for i in range(2)]
    for p in seq:print(p.name,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
    log=io.StringIO()
    with contextlib.redirect_stdout(log):
        verify_pair(seq,[START,END],MU)
    print(log.getvalue(),flush=True)
    vals=[list(map(F,s.split()[1:])) for s in log.getvalue().splitlines() if s.startswith('exact ')]
    assert len(vals)==2
    R=ids();prev=None
    for i,r in enumerate((START,END)):
        x,y,w=validate(base,'deep%d'%i,r,MU,False,R)
        assert vals[i]==[x,y]
        assert x>F(145,10**7) and y>F(15,100)
        if prev is not None:assert w==prev
        prev=w
    print('two independent calculations agree at',START,END,'with mu',MU,flush=True)
if __name__=='__main__':main()
