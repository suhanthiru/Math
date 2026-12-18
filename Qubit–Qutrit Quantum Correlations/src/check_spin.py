"""Rigorous counterexample to the two Wigner--Yanase replacements for
spin entropy production. It is a positive-gap state with positive actual rate.
The full-dimensional state is diagonal in the qutrit Q basis.
"""
from flint import arb,ctx

def calc(k,h):
    u=k*h
    x=u/10
    z=1-u
    s=z*z+x*x
    assert 0<z and s<1
    a=(1-s).sqrt()
    T=lambda s:s.sqrt().atanh()/s.sqrt()
    f=lambda s:s*T(s)+(1-s).log()/2
    b=z*z*(T(s)-T(z*z))
    return b, 2*x*x/(1+a), b+x*x*T(s), f(s)-f(z*z),f(s),f(z*z)

def main():
    for precision in (192,320):
        ctx.prec=precision
        h=arb(1)/4000
        # Weights 1/2 for u=h and 1/4 each for u=3h. The other
        # basis sees exactly the average state, with u=2h.
        j=[(x+z)/2-y for x,y,z in zip(*(calc(k,h) for k in [1,2,3]))]
        local,loss,rate,gap,quant,iq=j
        proxy=local+arb.pi()*loss/4
        assert abs(quant-iq-gap)<arb('1e-48')
        assert loss>0 and proxy<0<rate and gap>0 and iq>0
        for name,v in zip(['local','WY','pi/4 proxy','rate','gap','quantum','I_Q'],
                             [local,loss,proxy,rate,gap,quant,iq]):
            print(precision,name,v.str(26))
        print('coefficient needed',(-local/loss).str(24))

if __name__=='__main__':main()
