from boundslink import *
def pop(x):return x.bit_count()
Z=range(512)
def product_forbid(X,Y,rows):
    return sum((1<<(3*j+k)) for j,k in product(V,V) if any((X>>(3*i+j)&1) and (Y>>(3*i+k)&1) and (rows[k]>>(3*i+j)&1) for i in V))
def covers(H):
    # Parent row i sees subset of vertices j and of vertices k.
    D=[[[product_forbid(x<<(3*i),y<<(3*i),H) for y in range(8)] for x in range(8)] for i in V]
    for x in Z:
        a,b,c=[D[i][(x>>(3*i))&7] for i in V]
        for y in Z:
            yield x,y,511^(a[y&7]|b[y>>3&7]|c[y>>6])
def inspect():
    H=masks(12,18)
    A=Counter()
    for x,y,z in covers(H):
        A[pop(x),pop(y),pop(z)]+=1
    prof=sorted(((a,b,c,r) for (a,b,c),r in A.items() if a>=b>=c and a+b+c>=15),reverse=True)
    log('top',prof)
    for i in range(10):log('table',i,[max(c for a,b,c in A if (a,b)==(i,j)) for j in range(10)])
if __name__=='__main__':inspect()
