"""Certify failure of a proposed monotone qutrit reflection at all nine choices."""
from interval_gram import acb,arb,ctx,acb_mat,contribution,entropy,require

def test(vec,dilute=0,verbose=True):
    w=acb(-1,arb(3).sqrt())/2
    def gap(col):
        d=arb(int(bool(dilute)))
        V=acb_mat(list(zip(*col)))
        Y=V*V.conjugate().transpose()/len(col)
        norm=Y.trace().real
        for i in range(6):Y[i,i]+=d
        den=norm+6*d
        Y=Y/den
        t=norm if len(col)==1 else abs((V.conjugate().transpose()*V)[0,1])
        ev=[d+(norm+t)/2,d+(norm-t)/2]+[d]*4
        HA=entropy(acb_mat([[sum(Y[3*i+j,3*k+j] for j in range(3))
                           for k in range(2)] for i in range(2)]))
        HB=entropy(acb_mat([[Y[i,j]+Y[3+i,3+j] for j in range(3)] for i in range(3)]))
        h=lambda p:sum(contribution(x) for x in p)
        def mi(Y):
            p=[Y[i,i].real for i in range(6)]
            require(sum(p).contains(1),'trace')
            return h([sum(p[:3]),sum(p[3:])])+h([p[j]+p[3+j] for j in range(3)])-h(p)
        U=acb_mat([[(-1)**(a*b)*w**(i*j%3) for b in range(2) for j in range(3)]
                   for a in range(2) for i in range(3)])
        return HA+HB-h([x/den for x in ev])-mi(Y)-mi(U.conjugate().transpose()*Y*U/6)
    v=[acb(int(a.real),int(a.imag)) for a in vec]
    v=[(dilute or 1)*t for t in v]
    g=gap([v])
    values=[]
    if verbose:print('factor',vec,'scale',dilute,'G',g)
    for a in range(3):
        for b in range(3):
            f=[v[3*i+(2*a-j)%3]*w**((2*b*(j-a))%3) for i in range(2) for j in range(3)]
            h=gap([v,f])
            values.append(h-g)
            if verbose:print(a,b,'increase',h-g)
    return g,values
if __name__=='__main__':
    for bits in (192,256):
        ctx.prec=bits
        g,l=test([10,0,-3,0,-9j,1+3j],3)
        require(arb(1754)/10000<g and g<arb(1755)/10000,'original gap')
        require(all(t>arb(83)/10000 for t in l),'strict increase for all choices')
        print('VERIFIED',bits)
