"""Check all merged words directly. The file is an array of output bit masks.
Input mask t has the first left term in the least significant position.
Unit outputs use the same convention within the concatenated right blocks.
"""
from verify import unpack,require
import gzip,json,sys
from array import array

def fullcheck(path,expected):
    with gzip.open(path,'rb') as f:
        meta=json.loads(f.readline())
        z=array('Q')
        z.frombytes(f.read())
    require(meta['vector']==expected and meta['mode']=='full' and meta['k']==1 and meta['reduced'] is False and meta['format']=='uint64-le','wrong header')
    n,L,R=unpack(expected)
    N=1<<len(L)
    require(z.itemsize==8 and len(z)==N and meta['n']==n,'bad table')
    if sys.byteorder!='little':z.byteswap()
    length=sum(b for _,b in R)
    require(length<=64 and max(z)<1<<length,'output too wide')
    for p in range(n+1):
        x=sum(1<<j for j,(I,_) in enumerate(L) if p in I)
        y=0; pos=0
        for J,b in R:
            if p in J:y|=((1<<b)-1)<<pos
            pos+=b
        require(z[x]==y,'pin violation')
    count=0
    for i,(I,a) in enumerate(L):
        stride=1<<i
        for start in range(0,N,2*stride):
            for j in range(start,start+stride):
                if (z[j]^z[j+stride]).bit_count()>a:
                    raise ValueError(f'edge violation {j} {i}')
            count+=stride
    return dict(points=N,edges=count,right_bits=length,distinct_outputs=len(set(z)))

if __name__=='__main__':
    from pathlib import Path
    from encode import vector
    print(fullcheck('certificates/F7_full.u64.gz', vector(7,Path('records/F7.txt').read_text().strip())))
