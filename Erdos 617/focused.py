"""Integer proof of the scalar tests in focused.md.

Run contacts.py and deletion.py as well to verify the two input lemmas.
No floating point arithmetic or external libraries are used.
"""
from math import isqrt
from deletion import TABLE as PARTITION

S = 600_000_000_000
R = S//1500
T = S-R
UNIT = S//1000
STEP = S//2000
BOUNDS = (40,46,50,54,58,62,64,66,68,70,72,74,76,78,80,82,84,86,88)


def settings(endpoint, promotions, low):
    """Thresholds (sigma, beta, V) in thousandths."""
    if endpoint == 40 and promotions <= 1 and low >= 600:
        return 220,300,100
    if endpoint == 74 and promotions == 3 and low >= 150:
        return 210,360,110
    if endpoint == 76 and promotions == 3 and low >= 150:
        return 220,380,110
    if endpoint == 86 and promotions == 5 and low >= 50:
        return 220,420,110
    if endpoint == 88:
        if promotions == 4 and low >= 50:
            return 220,440,110
        if promotions == 5:
            return 230,440,120 if low >= 50 else 110
    return 215,max(300,4*endpoint+80),110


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


def controls(a,W,sigma,beta,V):
    P = stretch(a,V)
    require(V>=a+R and 0<beta<=S//2 and 0<sigma<=S//4 and beta*V>S*R, "parameters")
    L = ratio(T-isqrt(T*T-up(2*(2*S+beta)*a*S,beta)), 2*S+beta)+2
    require(0<L and L*beta<=W*S,"root range")
    require(beta*L*(2*S*T-(2*S+beta)*L)>=2*a*S**3, "lower endpoint")
    require(W*(2*beta*T-(2*S+beta)*W)>=2*a*S*beta, "upper endpoint")
    P2 = stretch(a,L)
    eta = P-S
    if L>V:
        require(0<=(P2-P)*a<=beta*(L-V),"load gain")
        # Interpolate the two stretches. The bound X on assigned mass
        # decreases as the union mass rises. Test on 64 subintervals.
        for i in range(64):
            X = up(64*(P*a-beta*V)-i*(beta*(L-V)-(P2-P)*a),64*S)+R
            right = V+up((i+1)*(L-V),64)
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
    J0 = S-x-up(W+R,2)
    V0 = V-ratio(R,beta)
    require(0<V0<=V<J0, "initial loads")
    return P,eta,x,bmax,co,xi,J0,V0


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
    q0 = min(q,up(min(a*W0,W*A),S-a))
    C = S*V*(S-a)//(a*A) if A else 0

    def K(t,s=S):
        # t rounds 1/beta upward. In the subtracted term reduce
        # its coefficient so the magnitude is never rounded up.
        require(h*s>=S and 0<s<=S and t>=S,"scales")
        L = h*s+mul(t,p)
        require(2*R*L<=S*S,"repair count")
        cc = ((t-1)*C)//t
        return (up(R*L*L,2*s*S)+up(R*(S-s)*max(0,v),S*S)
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
        coeff = max(0,t*theta-s*(S+theta))
        M = min(M,up(beta*(K(t,s)+up(U*coeff,S*S)),S-beta))
    B = M-min(T*u//S,u)
    return None if B<0 else (M,B)


def extension(j,h,a,W,sigma,V,x,bmax,co,xi,u,v,A,H,W0,M,B):
    gamma = R+ratio(B,2*sigma)
    Hcap = min(H,ratio(mul(a,co)-(x-a),co))
    Jr = S-x-up(W+R,2)-j*(R+sigma+x-a)
    slope = j*co-S
    J = Jr-mul(slope,Hcap)
    require(Jr>=J>=W>0 and slope>=0 and Hcap>=0,"ordinary loads")
    mw = min(W0,ratio(H,J))
    extra = up(W*H*slope,Jr*J)
    Pj = min(ratio(W0,J),ratio(W0,Jr)+extra)
    rest = max(0,A-j*a)
    Qj = min(mul(a,Pj),up(W*rest,J),up(W*rest,Jr)+mul(a,extra))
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
        require(0<t<=hi<=S and t*h>=S and 2*R*(h*S+Pj+e+j*S)<=S*S,"weight")
        L = mul(hi,h*S+Pj+e)+j*S
        q = Qj+mul(a,e)-u
        residual = max(0,mul(hi if q>=0 else t,q)+j*a)
        return M+up(R*L*L+S*residual**2,2*t*S)+mul(R,max(0,v))

    def prod(a0,b0):
        if min(a0,b0)<=0:
            return -10*S
        return a0*b0//S

    if j==2:
        full = S-2*sigma-2*R
        actual = full-ratio(M,T)-up(B*(S-sigma),sigma)
        gap = S
        for X in corners:
            light = S-a-2*(R+x-a+mul(co,X)+sigma)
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
    require(knee>=320*UNIT and S-a-xi-V>=end,"knee")
    def spent(d):
        return up(W*d,J)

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
        U = S-a-2*xi-2*high
        light = S-a-xi-high
        if min(U,rem,light)<=0 or y<low:
            return -10*S
        best = -10*S
        for k in (ratio(S,Jr),ratio(S,J),2500*UNIT,3*S,3500*UNIT,
                  4*S,5*S,6*S,ratio(S,U)):
            own = low*min(S*S,U*k)//(S*S)
            HH = min(prod(low,rem),prod(own,rem+low-own))
            mixed = prod(min(own,rem),light)
            e = mul(max(0,k-S*S//Jr),min(high,W0))
            for scale in (1000,850,700,550,400):
                t = scale*UNIT
                if k*t*W<=S**3:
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
    P,eta,x,bmax,co,xi,J0,V0 = controls(a,W,sigma,beta,V)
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
            margin,count = extension(j,h,a,W,sigma,V,x,bmax,co,xi,
                                     u,v,Ahigh,H,W0,M,B)
            protected += count
            gap = min(gap,margin)
    return intervals,active,protected,gap


def verify():
    require(S%6000==0 and 1500*R>=S and STEP>0,"scale")
    cases = intervals = active = protected = 0
    lower = 0
    gap = S
    for bound in BOUNDS:
        require(lower<bound,"range")
        cap = 700-7*lower
        W = (167 if bound<=78 else 180)*UNIT
        require(6*W>=S and 6*15**2<=1500,"growth")
        for g in range(6):
            for low in range(0,cap,50):
                triple = settings(bound,g,low)
                try:
                    cnt,m,n,d = case(9+g,bound*UNIT,low*UNIT,
                                     min(low+50,cap)*UNIT,W,g*W,triple)
                except ArithmeticError as exc:
                    raise ValueError((bound,W,g,low,triple),exc.args) from exc
                intervals += cnt
                active += m
                protected += n
                cases += 1
                gap = min(gap,d)
        lower = bound
    require(8*lower>=700,"tail")
    print("certified",cases,"cases",intervals,"intervals",active,"extensions of each type")
    print(protected,"short intervals used the protected-list bound")
    print("minimum final product margin at least",gap,"units of 1/",S)


if __name__=="__main__":
    verify()

