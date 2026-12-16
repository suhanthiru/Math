from layerlink import *
def match(M):
    return max(sum(M>>(3*i+j)&1 for i,j in enumerate(p)) for p in permutations(range(3)))
def masks(s,t):
    return [sum((1<<(3*i+j)) for i,j in product(V,V) if edge(i,s+j,t+k)) for k in V]
def degree():
    # Canonical pair at 0,6 or 0,3. Third layer can be earlier,
    # in between, or later. Use shifted labels for earlier layers.
    cases=[(-6,'before +'),(-3,'before -'),(3,'middle -'),(6,'middle +'),(12,'after +')]
    for s in [9,12]:
        for t,name in cases:
            if t==s:t+=6
            cover=masks(s,t)
            nums=Counter((m.bit_count(),sum(match(m&z) for z in cover)) for m in range(512) if m.bit_count()>=6)
            log(s,name,cover,sorted(nums.items()))
if __name__=='__main__':degree()
