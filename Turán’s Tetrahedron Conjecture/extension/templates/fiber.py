from light import *
@cache
def trans(m):
    return sum((m>>(3*i+j)&1)<<(3*j+i) for i,j in product(V,V))
@cache
def reindex(m,p,q):
    return sum((m>>(3*p[i]+q[j])&1)<<(3*i+j) for i,j in product(V,V))
S3=list(permutations(V))
@cache
def free(m):return min(reindex(m,a,b) for a,b in product(S3,S3))
@cache
def cols(m):return min(reindex(m,S3[0],b) for b in S3)
@cache
def rows(m):return tuple(((m>>(3*i))&7).bit_count() for i in V)
def eq6():
    sol=[]
    n=0
    for x,y,z in covers(masks(12,18)):
        n+=1<<pop(z)
        if min(pop(x),pop(y),pop(z))<6:continue
        u=free(x),free(y),free(z)
        sol.append(u)
        if len(set(u))==1 and u[0]==free(trans(x)):
            print((x,y,z),u,rows(x),rows(y),rows(trans(x)),rows(z),rows(trans(y)),rows(trans(z)))
    print('types',len(set(free(u) for u in Z)),'raw',n,'heavy',Counter(sol))
if __name__=='__main__':eq6()
