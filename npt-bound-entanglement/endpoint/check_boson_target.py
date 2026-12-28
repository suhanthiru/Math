"""Cross-check the physical target spectrum directly in the occupation basis."""
import numpy as np
from itertools import product
from math import comb
from verify_boson4 import spectrum
words=list(product(range(3),repeat=4))
types=sorted(set(tuple(sorted(x)) for x in words))
index=np.array([types.index(tuple(sorted(x))) for x in words])
U=np.eye(15)[index]
U/=np.linalg.norm(U,axis=0)
V=np.kron(U,U)
H=V.reshape((3,)*8+(225,))
for i in range(4):
    H=H-H.swapaxes(i,i+4)/2
target=V.T@H.reshape(V.shape)
expect=[]
for j,x in enumerate(spectrum(4)):
    d=(9-2*j)*(10-j)*(j+1)//2
    expect.extend([float(x)]*d)
assert len(expect)==225
err=max(abs(np.linalg.eigvalsh(target)-sorted(expect)))
assert err<1e-12
print('225 eigenvalues checked, maximum error',err)
