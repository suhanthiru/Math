"""Integer certificate for deletion.md.

Each input and output pair in TABLE is in thousandths. All quantities
inside box() are integers in 1/S units except the indicated indices,
the parameter theta_num and the interval for 1000 * lambda.
"""

from math import isqrt

S = 1_200_000_000
N, M, K = 24, 20, 100
TABLE = (
    (3, 45), (5, 60), (8, 75), (10, 80), (12, 90), (15, 105),
    (18, 115), (20, 120), (22, 130), (25, 140), (28, 150), (30, 160),
    (32, 165), (35, 175), (38, 185), (40, 195), (42, 200), (45, 210),
    (48, 225), (50, 230), (52, 235), (55, 250), (58, 260), (60, 265),
    (62, 275), (65, 290), (68, 305), (70, 315), (72, 325), (75, 340),
    (78, 355), (80, 370), (85, 400), (90, 440), (95, 490), (100, 550),
    (105, 625), (110, 720), (115, 850),
)


def up(n,d):
    if d<=0: raise ArithmeticError('bad denominator')
    return -(-n//d)


def box(u_num,theta_num,i,j):
    # Upper bound P, lower bound Plow. U is the excess cap.
    # These divisions are all exact with the above S, N and M.
    U = u_num*S//1000
    P = (i+1)*U//N
    Plow = i*U//N
    e = (1000+theta_num)*(U-Plow)//1000
    F = P*(j+1)//M
    s = isqrt(S*(e+Plow*(j+1)//M))+1
    p = (S-e)//2
    if p<=0 or p*p<=2*P*S:
        raise ArithmeticError('threshold',u_num,theta_num,i,j)

    # T bounds half the mass of high vertices.
    T = up(P*S,p+isqrt(p*p-2*P*S))
    d = p-up(S*F,2*p)
    if d>0:
        discr = d*d-up(S*P*(2*M-j),M)
        if discr>=0:
            den = d+isqrt(discr)
            if 2*T<den:
                T = min(T,up(S*P*(2*M-j),2*M*den))

    lower,upper = 0,1000
    for k in range(K+1):
        # Last interval starts at 2 and is unbounded.
        lo = p+k*(2*S-p)//K
        hi = p+up((k+1)*(2*S-p),K)
        mmax = hi if hi>=2*p else min(hi,up(F*S,2*p-hi))
        surcharge = s if hi>=2*S else up(2*S*e,2*S-hi)
        cap = up(surcharge+isqrt(surcharge**2+4*F*S)+1,2)
        b = min(s,mmax,cap)
        m = min(lo,mmax)
        other = b if not m else min(b,surcharge+up(F*S,m))

        breakpoint_mass = m if b<=surcharge else min(m,up(F*S,b-surcharge))

        # The desired inequality is linear in the multiplier. Keep
        # the whole interval of feasible integer numerators.
        for benefit,miss in ((b,breakpoint_mass),(other,m)):
            a = 1000*j*(benefit+T)-M*theta_num*miss
            c = 1000*M*(1000*(benefit+T)-theta_num*(lo-T))
            if a>0:
                lower = max(lower,up(c,a))
            elif a<0:
                upper = min(upper,c//a)
            elif c>0:
                upper = -1
            if lower>upper:
                raise ArithmeticError('no multiplier',u_num,theta_num,i,j,k,lower,upper)
    return lower


def verify():
    if S%(2*N*10**6) or S%(M*N*1000) or min(K,M,N)<=0:
        raise ArithmeticError('scale')
    count=0
    for u,t in TABLE:
        if not (0<u<1000 and 0<t<1000): raise ArithmeticError('range')
        for i in range(N):
            for j in range(M):
                box(u,t,i,j)
                count+=1
    print('certified',len(TABLE),'bounds,',count,'boxes,',count*(K+1),'degree intervals')


if __name__=='__main__':
    verify()

