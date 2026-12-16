from itertools import combinations
g=[sum(1<<((i+j*j)%17) for j in range(1,9)) for i in range(17)]
def bits(b):
    while b:
        u=b&-b
        yield u.bit_length()-1
        b^=u
def triangles(x):
    while x:
        i=(x&-x).bit_length()-1
        x&=x-1
        if any(g[j]&x&g[i] for j in bits(g[i]&x)):
            return True
    return False
n=[0]*18
for i in range(1<<17):
    if not triangles(i): n[i.bit_count()]+=1
print(g,n)
