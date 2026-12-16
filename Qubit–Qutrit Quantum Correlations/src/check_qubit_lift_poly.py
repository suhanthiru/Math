"""Second verification of the lift. Work directly from the binary
entropy Hessian with x-z and xz as variables. Use power coefficients
after a separate positive rational substitution in each coordinate.
"""
import sympy as sy
from flint import arb,ctx
from math import comb

def require(x,msg):
    if not x:raise ArithmeticError(msg)
def check():
    t,v,u,g=sy.symbols('t v u g')
    D=1-t
    d2=t/(1+v)**2
    p=v/(1+v);s=d2+2*p
    L=(1-s)+p**2
    A=(1+v)*(1-t*g)/(1-t)
    # L=(1-x^2)(1-z^2). Hessian diag(A-c_x,A-c_z)+2 T'(s) rr^T.
    Z=sy.factor(L*A**2-(2-s)*A+1)
    B=sy.factor(L*A*s-s+s**2-2*p**2)
    E=1-t*g**2;N=t*g*(1-g)+v*E
    require(sy.cancel(Z+t*N/((1+v)*D))==0,'constant term')
    R=sy.factor(B/(-Z*(1-s)))
    factor=(1+v)**2*(D-v**2)*g*N/v
    poly=sy.factor(factor*(R-1/g+sy.Rational(3,10)*(s-t)))
    # Check also the formula with the derivative of the reciprocal.
    ta=sy.factor(factor*(R-1/g)/(1+v))
    first=D*(1-g)*((2-t)*g-1)
    b=D*(3*g-1-(4-t)*g**2)+t*g*(1-g)
    c=1+t*g-2*g**2
    require(sy.cancel(ta-first-v*b-v**2*c-v**3*E)==0,'rational reduction')
    j=(2-(3-t)*g)/(2*D*t*g)
    require(sy.cancel(first+2*D**2*j*t*g*(1-g)-D*(1-g)**2)==0,'constant in tail')
    require(sy.cancel(c-2*D*j*t*g*(1-g)-(4*g-1)*(1-g)+D*g**2)==0,'quadratic in tail')
    print('Hessian, comparison and tail identities exact')
    x,y,z=sy.symbols('x y z')
    Q=sy.Rational
    knots=[Q(0),Q(3,8),Q(5,8),Q(4,5),Q(9,10),Q(15,16)]
    heights=[Q(k,1000) for k in (667,727,786,847,899,925)]
    vs=[Q(0),Q(1,5),Q(2,5),Q(1)]
    # Substitution m -> m/(1+m) and clearing denominators.
    # Use binomial expansion of each power monomial.
    for i in range(5):
        a0=knots[i]+x*(knots[i+1]-knots[i])
        a1=heights[i]+x*(heights[i+1]-heights[i])-y/200
        row=[]
        for l,r in zip(vs,vs[1:]):
            P=sy.Poly(poly.subs({t:a0,g:a1,v:l+(r-l)*z}),x,y,z)
            require(all(i<=j for i,j in zip(P.degree_list(),[6,3,4])),'degree')
            den,H=P.clear_denoms(convert=True)
            scores={}
            for (a,b,c),n in H.terms():
                for j in range(a,7):
                    for k in range(b,4):
                        for q in range(c,5):
                            loc=(j,k,q)
                            scores[loc]=scores.get(loc,0)+int(n)*comb(6-a,j-a)*comb(3-b,k-b)*comb(4-c,q-c)
            require(len(scores)==140 and min(scores.values())>0,'positive orthant')
            row.append(min((w*10**6)//(int(den)*comb(6,j)*comb(3,k)*comb(4,q))
                           for (j,k,q),w in scores.items()))
        print('positive orthant coefficients, normalized minima floor',row)
    ctx.prec=192
    def T(r):return r.sqrt().atanh()/r.sqrt()
    def G(r):return (1-(1-r)*T(r))/r if r>0 else arb(2)/3
    num=lambda q:arb(int(q.p))/int(q.q)
    for i in range(5):
        a,b=map(num,knots[i:i+2]);m=(a+b)/2
        w=G(m);dw=(T(m)-3*w/2)/m
        for x0,q in zip([a,b],heights[i:i+2]):
            require(G(x0)<num(q) and w+dw*(x0-m)>num(q)-arb(1)/200,'bounds')
    require((T(b)-1)/b>arb(6)/5,'tail')
    a,b=arb('0.526884245702121'),arb('0.526884245702123')
    for r,w in [(a,1),(b,-1)]:
        require(w*(T(r)+r*T(r)**2-1/(1-r))>0,'critical root')
    r=a.union(b)
    y=(r+2/T(r)-2).sqrt()
    require(arb('0.3239828951032')<y<arb('0.3239828951033'),'threshold')
    print('independent Arb threshold',y)
if __name__=='__main__':check()
