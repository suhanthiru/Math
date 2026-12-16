"""Independent adaptive Arb cover. X^2 replaces X, and F uses atanh.
No code, grid, or dyadic endpoint arithmetic from check_tracial.py is used.
"""
from flint import arb as R,ctx
from functools import lru_cache

zero,one=R(0),R(1)
def sq(x):return (x*x).max(zero)
def pos(x):return x.max(zero)
def rt(x):
    if x>=0:return x.sqrt()
    if x<=0:return zero
    return zero.union(x.upper().sqrt())
def FF(t):
    if t==0:return one
    return t/t.atanh()

@lru_cache(20000)
def param(i,j):
    A=R(i).union(R(j))
    return A,(1-R(j)**2).union(1-R(i)**2),FF((1-R(j)**2).sqrt())
@lru_cache(65536)
def point(j,k):
    s=(1-R(j)**2)*R(k)**2
    return FF(s.sqrt())

def cell(box,eps):
    i,j,k,l,y,w=box
    A,a2,Fa=param(i,j)
    m=R(k).union(R(l))
    Y=R(y).union(R(w))
    B=(1-R(w)).sqrt().union((1-R(y)).sqrt())
    L=(1-(1-R(i)**2)*R(l)**2).sqrt().union((1-(1-R(j)**2)*R(k)**2).sqrt())
    F=point(j,k)
    z=(1+eps*m)/2
    v=(1-eps*m)/2
    u=point(j,(1+eps*(k if eps==1 else l))/2)
    low=(1-R(j)**2)*((1+eps*R(k if eps==1 else l))/2)**2
    if low>one/2 or low>w*u**2:return True
    sz=a2*sq(z)
    sv=a2*sq(v)
    P=rt(1-sz)
    rad=rt(L*L-Y*F*F)
    large=(1+A*B).sqrt()
    small=(1+L*B).sqrt()
    end=(1+rad).sqrt()
    ha=1/large
    hl=m/small
    if eps>0:h=ha+hl
    else:h=(ha-m/end).max((1-m)/small)
    # Lower bound on S/a^2. The diagonal part may be discarded near a=0.
    S=sq(pos(h))+sq(ha)*sq(hl)/(sq(ha)+sq(hl))
    if a2>0:
        a=(1+Y)*a2
        D1=sq(B*B*pos(end-large))/a
        D2=sq(pos(rt(Y)*L/small-A-(small-1)))/a2
        S+=D1.max(D2)
    if not S>0:return False
    # Use a ball for x^2, so no monotonicity of k(1-x^2)^2 is needed.
    xmin=R(y)*pos(1-sz).lower()
    xmax=(R(w)*u**2).min(1-low)
    x2=xmin.union(xmax)
    scale=1/(10-4*(sz+x2).min(one))
    q=S/18-scale*sq(z)*sq(1-x2)
    if not q>0:return False
    # J/(X_0 v_phys)^2, with v_phys=a*v.
    T=one/3+Y/5+sz/30+sv/180
    den=P+(A+L)/2
    if not den>0:return False
    lower=T/den
    if A+L>0:lower*=1+4*sz/sq(A+L)
    if y>0 and 1-sz-sv/6>0:
        a=R(y).sqrt()
        lower=lower.max((a.atanh()/a-1)/(2*y*(1-sz-sv/6)))
    p=lower-scale*u**2
    if not p>0:return False
    # Compute the integral bound with a geometric middle point
    # and the power itself, retaining the linear estimate for wide boxes.
    kappa=one
    if A>0 and L>0:
        K=2/(3-(Y*sq(Fa/A)).min(one))
        W=A*L
        fmid=FF(rt(1-W.upper()))
        K2=2/(3-(Y*sq(fmid)/W).min(one))
        K=(K+K2)/2
        ratio=pos(A/L).min(one)
        kappa=1-ratio*(1-K)
        if ratio>0 and ratio<1:
            kappa=kappa.min((1-(ratio.log()*K).exp())/(1-ratio))
    if L>0:
        raw=z/(L*(A+L))
        if a2>0 and v>0:raw=raw.min(1/(4*a2*v))
    elif a2>0 and v>0:raw=1/(4*a2*v)
    else:return False
    diff=pos(raw*kappa*F/3-scale*P*z*(1-x2))
    return sq(diff)<p*q

def verify():
    ctx.prec=128
    counts=[]
    for eps in [1,-1]:
        stack=[((0.,1.,0.,1.,0.,1.),0)]
        total=0;mx=0
        while stack:
            b,depth=stack.pop()
            if cell(b,eps):
                total+=1;mx=max(mx,depth)
                continue
            if depth>=48:raise ArithmeticError(('unresolved',b))
            k=(2,4,0)[depth%3]
            u=(b[k]+b[k+1])/2
            if not b[k]<u<b[k+1]:raise ArithmeticError('dyadic subdivision')
            stack.extend([(b[:k]+(u,)+b[k+1:],depth+1),(b[:k+1]+(u,)+b[k+2:],depth+1)])
        print('sign',eps,'cells',total,'depth',mx,flush=True)
        counts.append(total)
    print('ARB DETERMINANT VERIFIED',sum(counts))
    return counts
if __name__=='__main__':verify()
