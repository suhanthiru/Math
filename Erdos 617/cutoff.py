"""Outward-rounded integer bounds for the large-order argument.

All quantities except indices and counts are in units 1/S. No runtime
search for parameters, external data, or numerical packages are needed.
See cutoff.md for the meaning of the inequalities.
"""
from math import isqrt

S = 600_000_000_000
R = S//6000
T = S-R
N = 14
W = S*167//1000
STEP = S//2000
BOUNDARIES = (0, 30, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 59)
# For each number of promotions, one triple per interval.
# Each six-digit string encodes sigma, beta, tau, in hundredths.
TABLE = (
    "232815 242817 232817 232817 222815 222815 223015 223215 223213 223213 223413 223613 223613 223813 224213",
    "232817 242817 242817 232817 232817 222815 222815 223215 223013 223213 223413 223613 223613 223813 224013",
    "242817 242817 242817 242817 233015 232815 222815 223015 223215 223213 223413 223413 223613 223813 223813",
    "252817 252817 242817 242817 242817 233015 233015 223015 223215 223415 223413 223413 223613 223813 223813",
    "262817 252817 252817 242817 243017 243017 233015 233015 233015 223415 233213 223413 223613 223613 223813",
    "262817 262817 262817 252817 253017 252817 242815 242815 233015 233215 233215 233413 233413 223613 223813",
)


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


def root(a):
    return isqrt(S*a)+1


def stretch(a, v):
    """P just above the smaller root of P(1-R-v-Pa/2)=1."""
    u = T-v
    P = ratio(u-isqrt(u*u-2*a*S),a)+1
    require(S<=P<=2*S and P*(2*S*u-P*a)>=2*S**3, "stretch")
    return P


def case(g, lo, hi, settings):
    h, paid = N+g, W*g
    a, A = hi*S//1000, (765-(N-2)*lo)*S//1000
    sigma, beta, tau = [int(settings[i:i+2])*S//100 for i in (0,2,4)]
    V = max(S//25, a+R)
    P = stretch(a,V)
    x = mul(P,a)
    require(0<beta<=S//2 and 0<sigma<S//2 and beta*V>S*R, "parameters")
    L = ratio(T-isqrt(T*T-up(2*(2*S+beta)*a*S,beta)), 2*S+beta)+2
    # beta * u * (1-R-(1+beta/2)*u) >= a at both endpoints.
    require(beta*L*(2*S*T-(2*S+beta)*L)>=2*a*S**3, "lower endpoint")
    require(W*(2*beta*T-(2*S+beta)*W)>=2*a*S*beta, "upper endpoint")
    P2 = stretch(a,L)
    eta = P-S
    if L>V:
        require((P2-P)*a<=beta*V-R*S,"extra assignments")
        require(P2*a+(S-beta)*L+R*S<=sigma*S, "last moved point")
        F = up(P2*beta*V,beta*V-R*S)
        eta = max(eta, up(a*F*F,2*beta*(2*S-beta))+up(P*R,2*S))
    require(eta>=V,"sign")
    big = max(V,L,tau)
    P3 = stretch(a,big)
    x3 = mul(P3,a)
    require(x3+max(tau,V)<=sigma and 2*big+x3+R<=2*S-4*sigma
            and 2*sigma*x3<=a*S, "final light rows")
    xi = R+up(a*(S-2*sigma),2*sigma)
    lam, U0 = xi+sigma, S-a-xi
    c = U0-tau
    require(c>=sigma and c>0, "move")
    require(2*x+W+R+2*V<2*S, "load")

    intervals = used = 0
    start = -mul(P-S,A)
    end = min(S,A+R)
    for lo_z in range(start,end,STEP):
        hi_z = min(end,lo_z+STEP)
        intervals += 1
        left = S-paid+hi_z
        Alow = max(0,lo_z-R,(-hi_z*S)//(P-S))
        Ahigh = min(A,left)
        if Alow>Ahigh:
            continue
        Wmax = left-Alow
        Htot = mul(eta,Ahigh)+hi_z
        if Htot<0:
            continue
        ps = min(ratio(Wmax,V),
                 ratio(2*(left+up((eta-V)*Ahigh+hi_z*S,V)),2*S-2*x-W-R-2*V))
        require(ps>=0,"aggregate load")
        qa = min(mul(a,ps),mul(beta,Ahigh))

        def energy(p,q):
            L0 = h*S+p
            require(2*R*L0<=S*S,"energy")
            return up(R*L0**2+S*max(0,q-lo_z)**2,2*S*S)

        def K(t):
            return energy(mul(t,ps),mul(t,qa))

        K0 = up(h*(h-1)*R*S-2*(S-h*R)*max(0,lo_z)
                +max(hi_z**2,lo_z**2), 2*S)
        k2 = K(2*S)
        k3 = K(ratio(S,beta))
        U = min(K(S),up((S-beta)*K0+beta*k3,S))
        if U<0:
            continue
        theta = S
        t_min = ratio(beta,S-beta)
        for _ in range(6):
            t = max(theta,t_min)
            M = min(k2, mul(t,K(S+ratio(S,t))), mul(theta,U)+mul(t_min,k3))
            qmin = S+lo_z-ratio(M,T)
            u = root(mul(S+theta,U))
            if qmin<=2*u:
                break
            theta = min(theta,ratio(u,qmin-2*u))

        B = M-min(T*lo_z//S,lo_z)
        if B<0:
            continue
        used += 1
        extra = up((S-c)*M,c)
        B += extra
        D = ratio(M,T)
        gamma = R+ratio(B,2*sigma)

        def extension(j):
            J = S-x-up(W+R,2)-j*lam
            require(J>=W, "load per point", j, lo_z, J)
            loss = min(Wmax,ratio(Htot,J))
            q_total = ratio(Wmax,J)+j*S
            q_weighted = up(min(a*Wmax,W*Ahigh),J)+j*a
            target = energy(q_total,q_weighted)+M+extra
            if j==2:
                n = min(S-D-2*gamma-2*sigma,S-a-2*lam)
                require(n>loss and (n-loss)*n>target*S, "pair", lo_z,n,loss,target)
                return
            require(2*sigma<=S-gamma, "knee")
            m = (S-gamma)//2
            for v,cap in ((sigma,min(U0-sigma,S-gamma-sigma)), (c,tau), (m,m)):
                remaining = v-loss-up(W*(v-sigma),J)
                require(remaining>0 and remaining*cap>target*S,
                        "single",lo_z,v,cap,remaining,target)
        extension(1)
        extension(2)
    return intervals, used


def verify():
    require(S%6000==0 and R*6000>=S and STEP>0, "scale")
    require(BOUNDARIES[0]==0 and BOUNDARIES[-1]*(N-1)>=765, "rank")
    require(len(TABLE)*W>=S and 5*(N+len(TABLE))**2<=6000, "growth")
    cases = intervals = used = 0
    for g,row in enumerate(TABLE):
        settings = row.split()
        require(len(settings)+1==len(BOUNDARIES), "table")
        for a,b,s in zip(BOUNDARIES,BOUNDARIES[1:],settings):
            require(a<b and len(s)==6, "data")
            try:
                count,active = case(g,a,b,s)
            except ArithmeticError as exc:
                raise ValueError(g,a,b,s,exc.args) from exc
            cases += 1
            intervals += count
            used += active
    print("certified",cases,"cases",intervals,"intervals",used,"extension tests of each kind")


if __name__=="__main__":
    verify()

