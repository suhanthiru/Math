"""Independent verification of the diagonal test on required steps."""
import gzip,json
from check_gap_strip import enumerate_exact, need
from check_one_step import verify

def inequalities(x,_):
    u,v,w,y,f,g,h,k,a,b,c,d = x
    p = u+v+w+y
    t = f+g+h+k
    n = p+t
    yield a+b+c+d-n
    yield n-3*t
    yield 4*(a+b)-3*(u+v+h+k)
    yield 4*(c+d)-3*(w+y+h+k)
    yield 4*(a+c)-3*(u+w+g+k)
    yield 4*(b+d)-3*(v+y+g+k)
    yield 2*n+4*(b+c)-3*(v+w+g+h)
    yield 2*n+4*(a+d)-3*(u+y+g+h)
    yield a+b-c-d
    yield a+c-b-d

def check():
    V = enumerate_exact(None,12,1,inequalities)
    n = len(V)
    peak = terms = mass = 0
    with gzip.open('cert/one_step_limit.jsonl.gz','rt') as source:
        for line in source:
            x,table = json.loads(line)
            if any(x[8:12]):continue
            V.remove(tuple(x[:8]+x[12:]))
            peak = max(peak,len(table))
            terms += len(table)
            mass = max(mass,verify(x,table))
    need(not V)
    print('BRANCH_PLUS_OK',n,'terms',terms,'peak',peak,'mass',mass)

if __name__=='__main__':check()
