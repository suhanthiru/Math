"""Integer proof of the scalar tests in linear.md.

Run contacts.py, deletion.py and sharper.py as well to verify the two input lemmas.
No floating point arithmetic or external libraries are used.
"""
from math import isqrt
from functools import cache
from sharper import TABLE as PARTITION

S = 600_000_000_000
R = S//1000
T = S-R
UNIT = S//1000
STEP = S//2000
A_MAX = 83*UNIT
W_MAX = 236*UNIT
CONFIGS = ((210,380,85),(215,290,92),(235,280,130),
           (225,290,110),(230,290,150))
# Upper end of the bin in thousandths, index into CONFIGS.
SWITCH = {
    7: ((190,0),(360,1)),
    8: ((40,0),(180,1),(250,3),(350,1)),
    9: ((20,0),(40,1),(130,2),(250,3),(320,1)),
    10: ((20,1),(180,2),(220,3),(260,1)),
    11: ((10,1),(180,2),(220,1)),
    12: ((140,2),(160,1)),
    13: ((50,2),(60,4),(100,2),(110,1)),
    14: ((50,2),)
}


def settings(h,end):
    return CONFIGS[next((i for limit,i in SWITCH.get(h,()) if end<=limit),0)]


def require(condition, *detail):
    if not condition:
        raise ArithmeticError(*detail)


def up(a, b):
    """Ceiling of a/b. The denominator must be positive."""
    if b <= 0:
        raise ArithmeticError("nonpositive denominator", b)
    return -(-a//b)


def mul(a,b):
    return up(a*b,S)


def ratio(a,b):
    return up(S*a,b)


def stretch(a, v):
    """P just above the smaller root of P(1-R-v-Pa/2)=1."""
    u = T-v
    P = ratio(u-isqrt(u*u-2*a*S),a)+1
    require(S<=P<=2*S and P*(2*S*u-P*a)>=2*S**3, "stretch")
    return P


@cache
def controls(a,W,sigma,beta,V):
    P = stretch(a,V)
    require(V>=a+R and 0<beta<=S//2 and 0<sigma<=S//4 and beta*V>S*R, "parameters")
    # Sloping cap on the unassigned mass.
    U = T+S*a//W
    L = ratio(U-isqrt(U*U-up(2*(2*S+beta)*a*S,beta)),2*S+beta)+2
    require(V<L and L*beta<=W*S,"root range")
    require(beta*L*(2*S*U-(2*S+beta)*L)>=2*a*S**3, "lower endpoint")
    require(2*beta*T>=(2*S+beta)*W,"upper endpoint")
    P2 = stretch(a,L)
    eta = P-S
    if L>V:
        require(0<=(P2-P)*a<=beta*(L-V),"load gain")
        # Interpolate the two stretches. The bound X on assigned mass
        # decreases as the union mass rises. Test on 2048 subintervals.
        for i in range(2048):
            X = up(2048*(P*a-beta*V)-i*(beta*(L-V)-(P2-P)*a),2048*S)+R
            right = V+up((i+1)*(L-V),2048)
            require(X>=0, "mass")
            eta = max(eta,up(X*(2*right+X+R),2*a))
    # x is rounded up. Make the same adjustment to the product eta*a.
    x = mul(S+eta,a)
    big = max(V,L)
    bmax = max(x+V,mul(P2,a)+mul(S-beta,L)+R)
    require(x+a+R<=sigma and 2*big+x+R<=2*S-4*sigma, "light rows")
    co = up(S*(S-2*sigma),2*sigma)
    xi = R+mul(a,co)
    require(co>=S and x-a<mul(a,co) and S-a-xi-V>=550*UNIT, "credits")
    J0 = S-max(x,up(W,2))-up(R,2)
    V0 = V-ratio(R,beta)
    require(0<V0<=V<J0, "initial loads")
    return P,eta,L,P2,co,J0,V0


def positive_square(t,s,q,q0,u,C):
    """Outward bound for the maximum on q0 <= y <= q,
    (t*y-s*u)_+^2 / (2*s) - t*C*(y-q0)^2.
    The bound also covers 0 <= y <= q0 without the subtracted term.
    """
    X = max(0,t*q0-s*u)
    width = q-q0
    den = 2*s*C-t*S
    if den>0 and X*S<=den*width:
        return up(X*X*C,S*S*den)
    Y = max(0,t*q-s*u)
    return max(up(X*X,2*s*S*S),
               up(S*Y*Y-2*s*t*C*width*width,2*s*S**3))


def repair(h,a,W,beta,V,u,v,A,H,W0,J0,V0):
    p = min(ratio(W0,V),up(S*(W0*V0+(J0-V0)*H),J0*V0))
    q = min(mul(a,p),mul(beta,A))
    Z,D = a*W0,W*A
    q0 = min(q,up(Z*D,(Z+D)*(S-a))) if Z+D else 0
    C = S*V*(S-a)//(a*A) if A else 0

    def K(t,s=S):
        # t rounds 1/beta upward. In the subtracted term reduce
        # its coefficient so the magnitude is never rounded up.
        require(h*s>=S and 0<s<=S and t>=S,"scales")
        L = h*s+mul(t,p)
        require(2*R*L<=S*S,"repair count")
        cc = ((t-1)*C)//t
        return (up(R*(L*L-h*s*s),2*s*S)+up(R*(S-s)*max(0,v),S*S)
                +positive_square(t,s,q,q0,u,cc))

    k0 = up(h*(h-1)*R*S-2*(S-h*R)*max(0,u)+max(u*u,v*v),2*S)
    t = ratio(S,beta)
    km = K(t)
    k1 = K(S)
    coeff = 2*S*S-2*R*(h*S+p)-S*max(0,v)
    if coeff>0:
        k1 -= coeff*max(0,u-q)//(2*S*S)
    U = min(k1,up((S-beta)*k0+beta*km,S))
    if U<0:
        return None
    k2 = K(2*S)
    qmin = S+u-ratio(k2,T)
    theta = S
    if qmin>0:
        for excess,cost in PARTITION:
            if excess*qmin*qmin>=1000*U*S:
                theta = cost*UNIT
                break
    M = min(k2,mul(theta,U)+up(beta*km,S-beta))
    extra = min(S,max(200*UNIT,t*theta//(S+theta)))
    for s in (250*UNIT,300*UNIT,400*UNIT,500*UNIT,600*UNIT,
              700*UNIT,800*UNIT,900*UNIT,extra):
        if h*s<S:continue
        coeff = max(0,t*theta-s*(S+theta))
        M = min(M,up(beta*(K(t,s)+up(U*coeff,S*S)),S-beta))
    B = M-min(T*u//S,u)
    return None if B<0 else (M,B)


def penalty(j,c,b,cap):
    # Maximum of (c+b*d)_+^2-d^2/j over 0<=d<=cap, scaled by S^2.
    d = S*S-j*b*b
    if d>0 and j*b*c*S<=d*cap:
        return up(max(0,c)**2*S*S,d)
    return max(max(0,c)**2,max(0,c+mul(b,cap))**2-cap*cap//j)


def extension(j,h,a,W,sigma,V,eta,beta,L,P2,co,u,v,A,H,W0,M,B):
    small = min(a,A)
    x = mul(S+eta,small)
    bmax = max(x+V,mul(P2,small)+mul(S-beta,L)+R)
    xi = R+mul(co,small)
    gamma = R+ratio(B,2*sigma)
    y = ratio(co-eta,co)
    Hcap = min(H,mul(small,y))
    Jb = S-up(W+R,2)-j*(R+sigma)
    c = S+(j+1)*eta-S*W//(2*a)
    slope = j*co-S
    cmax = max(0,c+mul(slope,y))
    Jr = Jb-max(0,mul(c,small))
    J = max(Jr-mul(slope,Hcap),Jb-mul(cmax,small))
    require(Jb>=W and Jb>=mul(cmax,a) and Jr>=J>0 and slope>=0 and Hcap>=0,
            "ordinary loads")
    rate = min(ratio(W,Jb),ratio(W0,J))
    mw = min(W0,ratio(H,J))
    extra = up(rate*H*slope,S*Jr)
    Pj = min(ratio(W0,J),ratio(W0,Jr)+extra,
             ratio(W0+mul(cmax,mul(rate,A)),Jb))
    cap = min(j*a,A)
    # For fixed X = max min(H_i,Hcap) over affected indices, the
    # ordinary loss term is bounded by min(W0,(H-X)/J). Use the
    # right end of its rounding interval for X, but keep W0 as
    # the loss at the true kink.
    kink = H-W0*J//S
    corners = [0,Hcap]
    if 0<kink<=Hcap:
        corners.append(kink)
    def loss(X):
        return W0 if X==kink else min(W0,ratio(H-X,J))

    def threshold(t,e=0,hi=None):
        if hi is None:
            hi = t
        require(0<t<=hi<=S and 2*R*(h*S+Pj+e+j*S)<=S*S,"weight")
        L0 = mul(hi,h*S+Pj+e)+j*S
        Q = mul(a,Pj+e)-u
        Q1 = mul(rate,A)+mul(a,e)-u
        residual = min(penalty(j,mul(hi if Q>=0 else t,Q),S,cap),
                       penalty(j,mul(hi if Q1>=0 else t,Q1),S-t*rate//S,cap))
        count = L0**2-h*t*t-j*S**2
        tail = up(R*max(0,S-t*h)*max(0,Q),S*S)
        return M+up(R*count+S*residual,2*t*S)+mul(R,max(0,v))+tail

    def prod(a0,b0):
        if min(a0,b0)<=0:
            return -10*S
        return a0*b0//S

    if j==2:
        full = S-2*sigma-2*R
        actual = full-ratio(M,T)-up(B*(S-sigma),sigma)
        gap = S
        for X in corners:
            light = S-small-2*(R+x-small+mul(co,X)+sigma)
            require(0<light<full,"light pair")
            # Enclose the value of the affine light function at
            # the true corner for the purpose of the weight t.
            lo = light*S//full
            hi = min(S,ratio(light+8,full))
            gap = min(gap,prod(actual-loss(X),light)-threshold(lo,0,hi))
        require(gap>0,"pair",u,gap)
        return gap,0

    split = 390*UNIT
    end = 550*UNIT
    knee = (S-gamma)//2
    require(knee>=320*UNIT and S-small-xi-V>=end,"knee")
    def spent(d):
        return mul(rate,d)

    def heavy(low,high,tail=False):
        # Test all breakpoints in b for the heavy-heavy product.
        # The mixed products are separately concave between corners.
        points = [low,high]
        if low<=knee<high:
            points.append(knee)
        HH = min(prod(b-mw-spent(b-sigma),
                      knee if b==knee else max(b,S-gamma-b))
                 for b in points)
        mixed = S
        for X in corners:
            U1 = S-x-R-mul(co,X)
            require(U1-V>=end,"tail switch")
            mm = loss(X)
            for b in (low,high):
                mixed = min(mixed,prod(b-mm-spent(b-sigma),U1-sigma),
                            prod(b-mm,U1-b))
            if tail:
                mixed = min(mixed,prod(U1-V-mm,V))
        best = -10*S
        for scale in (1000,850,700,550,400,300,250,200):
            t = scale*UNIT
            best = max(best,min(t*HH//S,mixed)-threshold(t))
        return best

    def protected(low,high):
        y = max(knee,S-gamma-high)
        rem = y-mw-spent(high-sigma)
        U = S-small-2*xi-2*high
        light = S-small-xi-high
        if min(U,rem,light)<=0 or y<low:
            return -10*S
        best = -10*S
        for k in (ratio(S,Jb),ratio(S,J),2500*UNIT,3*S,3500*UNIT,
                  4*S,5*S,6*S,ratio(S,U)):
            own = low*min(S*S,U*k)//(S*S)
            HH = min(prod(low,rem),prod(own,rem+low-own))
            mixed = prod(min(own,rem),light)
            e = mul(max(0,k-S*S//Jb),min(high,W0))
            for scale in (1000,850,700,550,400):
                t = scale*UNIT
                if k*t*min(W,W0)<=S**3:
                    best = max(best,min(t*HH//S,mixed)-threshold(t,e))
        return best

    def light_point():
        best = -10*S
        for scale in (250,350,450,550,650):
            t = scale*UNIT
            cost = threshold(t)
            margin = S
            for b in (sigma,bmax):
                y = S-gamma-b
                rem = y-mw-spent(b-sigma)
                margin = min(margin,prod(rem,min(b-x,y*t//S))-cost)
            best = max(best,margin)
        return best

    count = 0
    gap = min(heavy(end,end,True),heavy(split,end))
    require(gap>0,"long single",u,gap)
    if bmax>sigma:
        margin = light_point()
        require(margin>0,"light single",u,margin)
        gap = min(gap,margin)
    short = heavy(sigma,split)
    if short<=0:
        short = S
        for l in range(sigma,split,10*UNIT):
            b = min(split,l+10*UNIT)
            margin = heavy(l,b)
            if margin<=0:
                margin = protected(l,b)
                count += 1
            require(margin>0,"short single",u,l,margin)
            short = min(short,margin)
    return min(short,gap),count


def case(h,a,AL,A,W,paid,triple):
    sigma,beta,V = (x*UNIT for x in triple)
    P,eta,L,P2,co,J0,V0 = controls(a,W,sigma,beta,V)
    intervals = active = protected = 0
    gap = S
    top = min(S,A+R)
    for u in range(-mul(P-S,A),top,STEP):
        v = min(top,u+STEP)
        intervals += 1
        Alow = max(AL,0,u-R,(-v*S)//(P-S))
        Ahigh = min(A,S-paid+v)
        W0 = S-paid+v-Alow
        H = mul(eta,Ahigh)+v
        if Alow>Ahigh or H<0:
            continue
        result = repair(h,a,W,beta,V,u,v,Ahigh,H,W0,J0,V0)
        if result is None:
            continue
        M,B = result
        active += 1
        for j in (1,2):
            margin,count = extension(j,h,a,W,sigma,V,eta,beta,L,P2,co,
                                     u,v,Ahigh,H,W0,M,B)
            protected += count
            gap = min(gap,margin)
    return intervals,active,protected,gap


def verify():
    require(S%6000==0 and 1000*R>=S and STEP>0,"scale")
    cases = intervals = active = protected = 0
    gap = S
    a,W=A_MAX,W_MAX
    require(13*a*W>S*a+700*UNIT*W,"growth")
    for h in range(2,15):
        for low in range(0,700,10):
            paid = max(0,(h-2)*W-up(W*(700-low)*UNIT,a))
            if paid>S:continue
            triple = settings(h,low+10)
            try:
                cnt,m,n,d = case(h,a,low*UNIT,(low+10)*UNIT,W,paid,triple)
            except ArithmeticError as exc:
                raise ValueError((h,W,low,triple),exc.args) from exc
            intervals += cnt
            active += m
            protected += n
            cases += 1
            gap = min(gap,d)
        print(h,cases,active,gap,flush=True)
    print("certified",cases,"cases",intervals,"intervals",active,"extensions of each type")
    print(protected,"short intervals used the protected-list bound")
    print("minimum final product margin at least",gap,"units of 1/",S)


if __name__=="__main__":
    verify()
