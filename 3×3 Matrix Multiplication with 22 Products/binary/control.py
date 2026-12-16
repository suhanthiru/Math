"""Independent checks of 21-product uppers and generation of Rust fixtures."""
from geo import *
import json
import struct
def verify(i):
    v=json.loads(Path(f'upper{i}.json').read_text())
    line,s=v['line'],v['terms']
    assert v['id']==i and len(s)==21 and len(line)==3
    assert sorted(span(basis(line))[1:])==sorted(line)
    assert all(0<a<512 and a not in line and 0<b<512 and 0<c<512 for a,b,c in s)
    if i==484:assert line==[10,19,25]
    elif i==491:assert line==[84,163,247]
    else:raise ValueError(i)
    # Evaluate the B,C matrix units. The required A must agree mod the line.
    for j,k in product(range(9),repeat=2):
        r=1<<(3*(k%3)+j//3) if j%3==k//3 else 0
        for a,b,c in s:
            if b>>j&1 and c>>k&1:r^=a
        assert r in [0,*line]
    return [tuple(t) for t in s]
if __name__=='__main__':
    for i in (484,491):
        s=verify(i)
        print('21-term quotient',i,'81 unit-pair equations OK')
        if i==484:print(' '.join(str(z) for t in s for z in t))

