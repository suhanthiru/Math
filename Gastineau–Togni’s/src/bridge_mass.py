"""Labeled bridge counts by marking arbitrary subsets of bridges.

No cubic generator, automorphism code or packing input is used here.
p additional numbered incidences may be assigned to repeated vertices.
"""
from functools import cache
from math import comb, factorial
from mass import simple, connected


@cache
def all_graphs(n, p):
    if p > 3*n or (3*n-p) % 2:
        return 0
    total = 0
    for d in range(p//3+1):
        for c in range((p-3*d)//2+1):
            b = p-3*d-2*c
            a = n-b-c-d
            if a < 0:
                continue
            # a,b,c,d vertices with 0,1,2,3 labeled ports, respectively.
            vertex_sets = comb(n,d)*comb(n-d,c)*comb(n-d-c,b)
            assignments = factorial(p)//(2**c * 6**d)
            total += vertex_sets * assignments * simple(c,b,a)
    return total


@cache
def moment(n, p, k):
    """Connected graphs with ports and a k-element subset of bridges."""
    if n < 1 or k >= n or p > n+2 or (3*n-p) % 2:
        return 0
    if k == 0:
        # Remove the component of the first label if it is proper.
        return all_graphs(n,p) - sum(
            comb(n-1,m-1)*comb(p,q)*moment(m,q,0)*all_graphs(n-m,p-q)
            for m in range(1,n) for q in range(p+1))
    # Distinguish one of the k marked bridges. The side containing
    # label 0 is first. A new distinguished port remembers each end.
    total = 0
    for m in range(1,n):
        for q in range(p+1):
            weight = comb(n-1,m-1)*comb(p,q)
            for i in range(max(0,k-(n-m)),min(k,m)):
                total += weight * moment(m,q+1,i)*moment(n-m,p-q+1,k-1-i)
    assert total % k == 0
    return total // k


def exact(n, p=0):
    """Binomial inversion. Key b is the exact number of bridges."""
    freq = {}
    for b in reversed(range(n)):
        val = moment(n,p,b) - sum(comb(r,b)*w for r,w in freq.items())
        assert val >= 0
        if val:
            freq[b] = val
    if p == 0:
        assert sum(freq.values()) == connected(n)
    return dict(sorted(freq.items()))


if __name__ == '__main__':
    for n in range(4,25,2):
        print(n, exact(n), flush=True)
