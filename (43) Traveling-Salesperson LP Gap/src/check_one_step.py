"""Verify the one-step boundary theorem from the physical four vertices."""
import argparse, json, gzip
from collections import Counter
from check_gap_strip import enumerate_exact, need, ports


def constraints(x, unused):
    y = x[:12]
    W = sum(y)
    a,b,c,d = x[12:]
    yield a+b+c+d-W
    L = [a+b,c+d]
    R = [a+c,b+d]
    yield L[0]-L[1]
    yield R[0]-R[1]
    p = sum(y[:4])
    t = sum(y[4:8])
    g = sum(y[8:])
    yield 4*W-3*(p+2*t)
    yield W-3*(g+y[7])
    for k in [5,6]:
        yield 4*W-3*(p+2*(g+y[k]+y[7]))
    for i,volume in enumerate(L+R):
        odd = sum(m*ports(k)[i] for k,m in enumerate(y))
        yield 4*volume-3*odd
        yield 3*odd+4*(W-volume)-2*W
    # Inequalities for the two pairs of opposite links.
    for cross, mismatch in [(b+c,y[1]+y[2]), (a+d,y[0]+y[3])]:
        mismatch += y[5]+y[6]+y[9]+y[10]
        yield 2*W+4*cross-3*mismatch
        yield 3*p+6*g+4*cross-3*mismatch-6*y[8]


def verify(x,T):
    need(len(x)==16 and all(type(v) is int and v>=0 for v in x))
    r = list(constraints(x,None))
    need(r[0]==0 and min(r)>=0)
    mass = Counter()
    loads = [0]*6
    for coeff,k,f in T:
        need(type(coeff) is int and coeff>0 and type(k) is int and 0<=k<12)
        need(len(f)==6 and all(type(m) is int and 0<=m<=2 for m in f))
        need(min(f[-2:])>0)
        need(sum(f[:4])<=2)
        e,w,s,t = ports(k)
        deg = [w,e,s,t]
        comp = [{i} for i in range(4)]
        for j,(u,v) in enumerate([(0,3),(0,2),(1,3),(1,2),(0,1),(2,3)]):
            if f[j]:
                loads[j] += coeff*f[j]
                deg[u] += f[j]
                deg[v] += f[j]
                Q = comp[u]|comp[v]
                for z in Q:comp[z]=Q
        need(all(n>0 and n%2==0 for n in deg))
        need(len(comp[0])==4 if k<8 else len(comp[0]|comp[3])==4)
        mass[k] += coeff
    total = sum(mass.values())
    W = sum(x[:12])
    need(total>0 and W>0)
    need(all(total*x[k]==W*mass[k] for k in range(12)))
    need(all(3*W*w<=4*total*v for w,v in zip(loads,[*x[12:],W,W])))
    return total


def check(path):
    U = enumerate_exact(None,16,1,constraints)
    n = len(U)
    count = size = weight = rails = 0
    with gzip.open(path,'rt') as f:
        for line in f:
            x,T = json.loads(line)
            weight = max(weight,verify(x,T))
            U.remove(tuple(x))
            size = max(size,len(T))
            rails = max(rails,max(sum(z[2][:4]) for z in T))
            count += len(T)
    need(not U)
    print('ONE_LAWS_OK',n,'terms',count,'peak',size,'mass',weight,'rails',rails)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--file',default='cert/one_step_limit.jsonl.gz')
    check(parser.parse_args().file)
