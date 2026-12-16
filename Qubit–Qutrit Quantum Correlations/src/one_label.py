"""Numerical inverse for the five qutrit comparisons in the information-region theorem.

Usage: python src/one_label.py label .62 .73
The scalar construction uses arbitrary precision to accommodate very rare signals.
It is a demonstration, not an interval proof. Use decimal strings for the inputs.
"""
import argparse
from mpmath import mp as m

KINDS = ("label", "relative", "hellinger", "bkm", "wy")

def bisect(fn, a, b, n):
    """Require fn(a)<=0<=fn(b), no monotonicity needed."""
    a, b = m.mpf(a), m.mpf(b)
    for _ in range(n):
        t = (a+b)/2
        y = fn(t)
        if y == 0:
            return t
        if y > 0: b = t
        else: a = t
    return (a+b)/2

def xlog(x, y):
    return x*m.log(y) if x else 0

def div(kind, a, b):
    if kind == "hellinger":
        return sum((m.sqrt(x)-m.sqrt(y))**2 for x,y in zip(a,b))
    return sum(xlog(x,x/y) for x,y in zip(a,b) if x)

def axis_value(kind, t):
    b = 2*(1-m.cos(t))/9
    a = 1-2*b
    if kind == "label":
        return (xlog(a,2*a/(a+b))+xlog(b,2*b/(a+b)))/m.log(2)
    if kind in ("bkm", "wy"):
        return (a-b)**2/(a+b)
    return div(kind, [(a+b)/2]*2, [(a+3*b)/4,(3*a+b)/4])/div(
            kind, [m.mpf(".5")]*2, [m.mpf(".25"),m.mpf(".75")])

def forward(kind, s, c):
    """Retained fraction with the ternary laws reduced to the single revealing cell."""
    if c == 0 or c == 1:
        return c
    if kind in ("bkm", "wy"):
        return c*(1-s)/(1-c*s)
    if kind == "hellinger":
        def dist(z):
            return z*(1-m.sqrt(s))**2+z*z*(1-s)**2/(m.sqrt(1-z)+m.sqrt(1-s*z))**2
        return dist(s*c)/dist(s)
    if kind == "relative":
        def d(z):
            return -z*m.log(s)+(1-z)*(m.log1p(-z)-m.log1p(-s*z))
        return d(c*s)/d(s)
    if s > m.mpf(".5"):
        # The prior on w can be exponentially small near the origin.
        r = 1-s
        a = -s*m.log1p(-r)
        return (a*c-s*(1-c)*m.log1p(r*c/(1-c))-r*m.log(1-c+r*c))/(a-r*m.log(r))
    def h(z):
        return -z*m.log(z)-(1-z)*m.log1p(-z)
    return (h(c*s)-s*h(c))/h(s)

def inverse(kind, s, target, n):
    if target == 1: return m.one
    if kind in ("bkm", "wy"): return target/(1-s+s*target)
    if kind == "hellinger":
        # cos(delta)=1-target*(1-cos(delta_max)), with stable half-angle factors.
        diff = (1-m.sqrt(s))**2
        loss = target*(s*diff+s*s*(1-s)**2/(m.sqrt(1-s)+m.sqrt(1-s*s))**2)/2
        return loss*(2-loss)/(s*(diff+2*m.sqrt(s)*loss))
    return bisect(lambda c: forward(kind,s,c)-target, 0, 1, n)

def construct(kind, u, v, digits=15):
    """Return (prior, y, w, achieved pair). See the CLI below for signal conventions."""
    if kind not in KINDS or digits < 6: raise ValueError("unknown comparison or too few digits")
    with m.workdps(3*digits+30):
        u, v = m.mpf(u), m.mpf(v)
        if not (0 <= u <= 1 and 0 <= v <= 1): raise ValueError("outside unit square")
        theta = m.acos(1/m.sqrt(3))
        # Equivalent algebraic test, treating rational endpoints exactly at this precision.
        if 3*u*v >= 1 and (3*(u+v)-2)**2 >= 12*u*v:
            raise ValueError("on or above the excluded arc")
        n = 4*digits+24
        if u == 0 or v == 0:
            s = m.mpf(".5")
            z = max(u,v)
            t = 2*m.pi/3 if z == 0 else (m.zero if z == 1 else
                    bisect(lambda t: z-axis_value(kind,t),0,2*m.pi/3,n))
            e = m.exp(1j*t)
            a,b = (1+2*e)/3, (1-e)/3
            y, w = [a,b,b], [b,a,b]
            out = (axis_value(kind,t) if z else m.zero, m.zero)
            if v > 0:
                def F(z):
                    return [sum(x*m.expjpi(m.mpf(2*j*k)/3) for k,x in enumerate(z))/m.sqrt(3)
                            for j in range(3)]
                y, w, out = F(y), F(w), out[::-1]
        else:
            def angles(logit):
                if kind == "label" and logit > 0:
                    if logit > 1e6: raise ArithmeticError("complementary prior too small to return")
                    s = m.fsub(1,1/(1+m.exp(logit)),exact=True)
                else:
                    s = 1/(1+m.exp(-logit))
                    if s == 1: raise ArithmeticError("increase --digits for this point")
                return s, [m.acos(m.sqrt(inverse(kind,s,z,n+16))) for z in (u,v)]
            def test(logit):
                return theta-sum(angles(logit)[1])
            a, b = -1, 1
            while test(a)>0:
                a *= 2
                if a < -10**(digits+4): raise ArithmeticError("increase --digits near the arc")
            while test(b)<0: b *= 2
            s,(phi,_) = angles(bisect(test,a,b,n))
            r = 1/m.sqrt(2)
            y = [m.cos(phi), m.sin(phi)*r, m.sin(phi)*r]
            w = [m.zero, r, -r]
            out = tuple(forward(kind,s,m.cos(t)**2) for t in (phi,theta-phi))
        if max(abs(u-out[0]),abs(v-out[1])) > m.power(10,-digits):
            raise ArithmeticError("failed to converge, increase --digits")
        return s, y, w, out

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("kind",choices=KINDS)
    ap.add_argument("u")
    ap.add_argument("v")
    ap.add_argument("--digits", type=int, default=15)
    a = ap.parse_args()
    m.dps = 3*a.digits+30
    s, y, w, out = construct(a.kind,a.u,a.v,a.digits)
    print(dict(label="Signals y,w with probabilities s,1-s",
               relative="P=B_s, T=B_(s^2)",
               hellinger="P=B_s, T=B_(s^2)",
               wy="beta=B_s, H=P_y-P_w",bkm="beta=B_s, H=P_y-P_w")[a.kind])
    print("B_t=t P_y + (1-t) P_w. Rays in standard coordinates. R=F_3.")
    for key,x in (("s", s),("1-s", 1-s),("y",y),("w",w),("(u,v)",out)):
        print(key, m.nstr(x,a.digits+5))

if __name__ == "__main__":
    main()
