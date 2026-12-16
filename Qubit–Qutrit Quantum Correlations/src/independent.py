"""Independent high precision recomputation with scalar loops and mpmath.
This is diagnostic, separate from the two interval computations in checks.py.
"""
import json
import mpmath as mp

def mi(r,na=2,dps=80):
    mp.mp.dps=dps
    N=r.rows
    nb=N//na
    a=mp.matrix(na);b=mp.matrix(nb)
    for i in range(N):
        for j in range(N):
            k,l=divmod(i,nb);u,v=divmod(j,nb)
            if k==u:b[l,v]+=r[i,j]
            if l==v:a[k,u]+=r[i,j]
    def entropy(x):
        v=mp.eighe(x,eigvals_only=True)
        if min(v)<-mp.power(10,8-dps):raise ArithmeticError('negative eigenvalue')
        return -mp.fsum(z*mp.log(z) for z in v if z>0)
    def check(fourier):
        tab=[[mp.mpf('0') for j in range(nb)] for i in range(na)]
        for i in range(na):
            for j in range(nb):
                if fourier:
                    ket=[mp.expjpi(2*(mp.mpf(i)*x/na+mp.mpf(j)*y/nb))
                         for x in range(na) for y in range(nb)]
                    tab[i][j]=mp.re(mp.fsum(r[k,l]*ket[l]*mp.conj(ket[k])
                                     for k in range(N) for l in range(N)))/N
                else:tab[i][j]=mp.re(r[nb*i+j,nb*i+j])
        row=[mp.fsum(t) for t in tab]
        col=[mp.fsum(t) for t in zip(*tab)]
        return mp.fsum(p*mp.log(p/(row[i]*col[j])) for i,t in enumerate(tab)
                       for j,p in enumerate(t) if p>0)
    q=entropy(a)+entropy(b)-entropy(r);iq=check(False);ir=check(True)
    return [q,iq,ir,q-iq-ir]

def gram_from_decimal(factor):
    W=mp.matrix([[mp.mpc(str(x),str(y)) for x,y in zip(rr,ii)]
                 for rr,ii in zip(factor['re'],factor['im'])])
    G=W*W.H
    return G/mp.fsum(mp.re(G[k,k]) for k in range(G.rows))

def main():
    mp.mp.dps=90
    for name in ['balanced','biased','strong','roundoff']:
        r=json.load(open('inputs/'+name+'.json'))
        g=gram_from_decimal(r['factor'])
        print(name,*(mp.nstr(t,23) for t in mi(g,dps=90)))
if __name__=='__main__':main()
