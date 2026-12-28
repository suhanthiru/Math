"""Check the sharp four-copy curve at the stated right endpoint."""
from verify_graded import *
def curve(D,u,v):
    return sum((v-2*u)**(D.k-j)*u**(j-1)*D.target(j) for j in range(1,D.k+1))
def verify(u=7,v=18,k=4,filename=None):
    path=Path(filename) if filename else Path(__file__).with_name(f"curve{k}-{u}-{v}.json.gz")
    b=path.read_bytes()
    print("sha256",hashlib.sha256(b).hexdigest())
    data=json.loads(gzip.decompress(b))
    if k==4:
        ref=json.loads(gzip.decompress(Path(__file__).with_name("graded4.json.gz").read_bytes()))
        assert data['frames']==ref['frames']
        print("compression matrices agree with the graded certificate")
    check(data,k,((u,v),),curve)
    print("verified sharp curve at",u,"/",v,"sites",k)
if __name__=='__main__':
    assert __debug__
    verify(*map(int,sys.argv[1:]))
