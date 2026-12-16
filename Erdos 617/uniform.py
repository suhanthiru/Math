"""Integer certificate for uniform.md. All bounds are rounded outwards.

This file imports the finite table from deletion.py. Run that certificate
and contacts.py separately to check the two inputs to the proof.
"""
from math import isqrt
from deletion import TABLE as PARTITION

S = 600_000_000_000
R = S//3000
T = S-R
STEP = S//2000
# The first column is the upper endpoint in thousandths. The last row
# is for rank 12. Each nine-digit number stores sigma, beta, tau (per mille).
CASES = (
    (30, 167, "240240125 240240125 250240125 250240145 250240145 250240145"),
    (34, 167, "250260145 250260145 250240145 250240145 250240145 250240145"),
    (37, 167, "240260145 240260145 250260145 250260145 250260145 250260145"),
    (40, 167, "240280145 240280145 240280145 240280145 240280145 250260145"),
    (42, 167, "230280145 240280145 240280145 240280145 240280145 250260145"),
    (44, 167, "230300145 230300145 230280145 240280145 240280145 250280145"),
    (46, 167, "220300145 230300145 230280145 230280145 240300145 250280145"),
    (48, 200, "220320145 220320145 230320145 240320145 250320145"),
    (50, 200, "210320145 220320145 230320145 230320145 240320145"),
    (52, 200, "210320145 220320145 220320145 230320145 240320145"),
    (54, 200, "210320145 210320145 220320145 230320145 230320145"),
    (56, 200, "210340165 210340145 210340145 220340165 230340145"),
    (58, 200, "210340165 210340145 210340145 220340145 230340145"),
    (60, 200, "210340165 210340145 210340145 210340145 220340165"),
    (62, 200, "210360165 210360145 210360145 210360145 220360165"),
    (64, 200, "200360165 200360165 210360145 210360145 220360145"),
    (65, 200, "210360165 210360165 210360145 210360145 220360145"),
    (50, 200, "250320145 250320145 250320145 250320145 250320145"),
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


def case(h,a,A,W,paid,settings):
    sigma, beta, tau = [int(settings[i:i+3])*S//1000 for i in (0,3,6)]
    V = max(S//25, a+R)
    P = stretch(a,V)
    require(0<beta<=S//2 and 0<sigma<32*S//100 and beta*V>S*R, "parameters")
    L = ratio(T-isqrt(T*T-up(2*(2*S+beta)*a*S,beta)), 2*S+beta)+2
    require(0<L and L*beta<=W*S,"root range")
    require(beta*L*(2*S*T-(2*S+beta)*L)>=2*a*S**3, "lower endpoint")
    require(W*(2*beta*T-(2*S+beta)*W)>=2*a*S*beta, "upper endpoint")
    P2 = stretch(a,L)
    eta = P-S
    if L>V:
        require((P2-P)*a<=beta*V-R*S,"extra assignments")
        f = up(P2*beta*V,beta*V-R*S)
        eta = max(eta,up(a*f*f,2*beta*(2*S-beta))+up(P*R,2*S))
    require(eta>=V,"sign")
    x = mul(S+eta,a)
    big = max(V,L,tau)
    P3 = stretch(a,big)
    x3 = mul(P3,a)
    bmax = max(x3+max(tau,V),mul(P2,a)+mul(S-beta,L)+R)
    require(x3+V<=sigma and 2*big+x3+R<=2*S-4*sigma
            and 2*sigma*x3<=a*S,"final light rows")
    xi = R+up(a*(S-2*sigma),2*sigma)
    lam, U0 = xi+sigma, S-a-xi
    c = U0-tau
    require(0<tau and c>=55*S//100,"move")
    require(2*x+W+R+4*V<2*S,"load")

    def denominator(j):
        J = S-x-up(W+R,2)-j*lam
        require(J>=W>0,"ordinary load",j,J,W)
        shift = J+W//2+a
        disc = shift**2-2*S*a
        if disc<0:
            return J,J
        boost = min(J*S//(S-W),J+W//2,(shift+isqrt(disc))//2)
        if (boost<=J or
            2*boost*(J+W//2-boost)<a*max(0,S-2*boost)):
            return J,J
        return J,boost

    denominators = [None,denominator(1),denominator(2)]
    intervals = used = 0
    start = -mul(P-S,A)
    end = min(S,A+R)
    gap = S
    for lo in range(start,end,STEP):
        hi = min(end,lo+STEP)
        intervals += 1
        left = S-paid+hi
        Alow = max(0,lo-R,(-hi*S)//(P-S))
        Ahigh = min(A,left)
        if Alow>Ahigh:
            continue
        Wmax = left-Alow
        Htot = mul(eta,Ahigh)+hi
        if Htot<0:
            continue
        ps = min(ratio(Wmax,V),
                 ratio(2*(left+up((eta-V)*Ahigh+hi*S,V)),2*S-2*x-W-R-2*V))
        require(ps>=0,"aggregate load")
        qa = min(mul(a,ps),mul(beta,Ahigh))

        # The mass q0 can be rounded upward before the penalty test.
        if Ahigh:
            q0 = min(qa, isqrt(up(beta*Ahigh*min(a*Wmax,W*Ahigh),S*(S-a)))+1)
            coef = S*V*(S-a)//(a*Ahigh)
        else:
            q0 = coef = 0

        def K(t):
            # The right hand side is nondecreasing in t. The check on
            # the scaled graph uses the actual t before rounding.
            L0 = h*S+mul(t,ps)
            require(2*R*L0<=S*S, "energy")
            k = up(R*L0**2+S*max(0,mul(t,q0)-lo)**2,2*S*S)
            k += up(t*max(0,-lo)*(qa-q0),S*S)
            k += up(t*max(0,t-2*coef)*(qa*qa-q0*q0),2*S**3)
            return k

        K0 = up(h*(h-1)*R*S-2*(S-h*R)*max(0,lo)
                +max(hi**2,lo**2),2*S)
        k2 = K(2*S)
        k3 = K(ratio(S,beta))
        U = min(K(S),up((S-beta)*K0+beta*k3,S))
        if U<0:
            continue
        theta = S
        qmin = S+lo-ratio(k2,T)
        if qmin>0:
            for excess,cost in PARTITION:
                if excess*qmin*qmin>=1000*U*S:
                    theta = cost*S//1000
                    break
        M = min(k2,mul(theta,U)+up(beta*k3,S-beta))
        B = M-min(T*lo//S,lo)
        if B<0:
            continue
        B += up((S-c)*M,c)
        used += 1
        gamma = R+ratio(B,2*sigma)

        def check(j):
            J,boost = denominators[j]
            loss = min(Wmax,ratio(Htot,boost))
            p = ratio(Wmax,J)
            q = up(min(a*Wmax,W*Ahigh),J)
            require(c>=max(0,q-lo+ratio(M,c))+j*a,"movement",lo,j)
            require(2*R*(h*S+p+j*S)<=S*S,"energy",lo,j)

            def threshold(t):
                require(0<t<=S and t*h>=S,"sampling multiplier",t)
                L0 = mul(t,h*S+p)+j*S
                residual = max(0,mul(t,q-lo)+j*a)
                return M+up(R*L0*L0+S*residual**2,2*t*S)+mul(R,max(0,hi))

            def product(left,right,cost):
                nonlocal gap
                require(left>0 and right>0 and left*right>S*cost,
                        "product",lo,j,left,right,cost)
                gap = min(gap,left*right//S-cost)

            if j==2:
                full = S-2*R-2*sigma
                D = full-ratio(M,T)-up(B*(S-sigma),sigma)-loss
                light = S-a-2*lam
                t = light*S//full
                product(D,t*full//S,threshold(t))
                return

            knee = (S-gamma)//2
            b1,b2 = 32*S//100,55*S//100
            require(b1<=knee<b2,"knee")
            for l,u,t in ((sigma,b1,S),(b1,b2,65*S//100),(b2,c,35*S//100)):
                cost = threshold(t)
                for b in (l,u,knee) if l<=knee<u else (l,u):
                    first = b-loss-up(W*(b-sigma),J)
                    heavy = max(b,S-gamma-b)
                    if b==knee:
                        heavy = knee
                    second = min(t*heavy//S,max(tau,U0-b-int(b==knee)))
                    product(first,second,cost)

            if bmax>sigma:
                t = 45*S//100
                cost = threshold(t)
                for b in (sigma,bmax):
                    long = S-gamma-b
                    first = long-loss-up(W*(b-sigma),J)
                    second = min(b-x3,t*long//S)
                    product(first,second,cost)
        check(1)
        check(2)
    return intervals,used,gap


def verify():
    require(S%3000==0 and 3000*R>=S and STEP>0,"scale")
    cases = intervals = active = 0
    low = 0
    gap = S
    for i,(bound,w,values) in enumerate(CASES):
        last = i==len(CASES)-1
        N = 12 if last else 11
        if not last:
            require(low<bound,"range")
            cap = 700-9*low
        else:
            cap = 700-10*low
            require(bound>=cap>0,"tail")
        W = w*S//1000
        grid = values.split()
        require(len(grid)*W>=S and 6*(N+len(grid))**2<=3000,"growth")
        for g,triple in enumerate(grid):
            require(len(triple)==9 and g*W<S,"data")
            try:
                count,used,margin = case(N+g,bound*S//1000,cap*S//1000,W,g*W,triple)
            except ArithmeticError as exc:
                raise ValueError((bound,w,N,g,triple),exc.args) from exc
            intervals += count
            active += used
            cases += 1
            gap = min(gap,margin)
        low = bound
    print("certified",cases,"cases",intervals,"intervals",active,"extensions of each type")
    print("minimum final product margin at least",gap,"units of 1/",S)


if __name__=="__main__":
    verify()

