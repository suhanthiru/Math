"""Five-letter parity and height tables, independent of all graph input."""
from itertools import combinations,product
from maps import check,OUT
from cuts import W5,singles
import json
V=tuple(range(5))
A=('01 02 13 24 34','01 03 12 23')
L=[a.split() for a in A]
R=[sorted(set(map(singles,W5))-set(a)) for a in L]

def signs(odd):
    a=1
    s=[a]
    for i in range(1,5):
        if str(i) in odd:a=-a
        s.append(a)
    check((s[0]!=s[4])==('0' in odd))
    return tuple(s)

def survives(S,s):
    # Necessary when the length parity class on the capped torus is nonzero.
    for t in S:
        for x,y in (t,t[::-1]):
            i,j=int(x),int(y)
            for k in V:
                if k==i or ''.join(sorted([y,str(k)])) not in S:continue
                p,q=sorted(set(V)-{i,j,k})
                cross=(p<i<q)!=(p<k<q)
                if not cross or s[i]!=s[k] or s[p]==s[q]:break
            else:return False
    return True

def masksteps(s,M):
    h=0;w=''
    def gray(i):return (0,1,3,2)[i%4]
    for i,z in enumerate(s):
        x=h+z*(-2 if i in M else 1)
        w+=str(gray(x)^gray(h))
        h=x
    return h,w

def levels(s):
    Y={}
    for bits in product((0,1),repeat=5):
        M=[i for i in V if bits[i]]
        h,w=masksteps(s,M)
        if h==-4:
            Y[''.join(map(str,M))]=[w,singles(w)]
    return Y

def frozen(S,rows):
    blocks={frozenset(map(int,m)) for m,(w,a) in rows.items() if a in S}
    return ''.join(str(i) for i in V if all(m^{i,(i-1)%5} not in blocks for m in blocks))

def prefixes(a):
    return [sum(int(i)<j for i in a) for j in V]

def osc(x,y):
    v=[a-b for a,b in zip(x,y)]
    return max(v)-min(v)

def main():
    odd=[''.join(map(str,t)) for k in [0,2,4] for t in combinations(V,k)]
    out={}
    for i in range(2):
        out['conflict'+str(i+2)]=sorted([p for p in odd if all(survives(S,signs(p)) for S in (L[i],R[i]))])
    check(out['conflict2']==['','0123','0234','14'])
    check(out['conflict3']==['','0124','0234','13'])
    all_even=levels(signs(''))
    split=levels(signs('14'))
    out.update(even=all_even,split=split)
    check(len(all_even)==10 and len(split)==5)
    check(frozen(L[1],all_even)=='01234')
    check(frozen(R[0],all_even)=='023')
    check(frozen(R[0],split)=='01234')
    check({a for w,a in split.values() if a in R[0]}=={'12','23'})
    for a in L[1]:
        check(any(osc(prefixes(a),prefixes(b))==2 for b in L[1]))
    out['prefix']={a:[prefixes(a)[i] for i in (0,2,3)] for a in R[0]}
    check(out['prefix']=={'03':[0,1,1],'04':[0,1,1],'14':[0,1,1],'12':[0,1,2],'23':[0,0,1]})
    print('nonzero parity class',out['conflict2'],out['conflict3'])
    print('odd height masks',out['split'])
    (OUT/'pentagon.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')

if __name__=='__main__':main()
