"""Integer interval proof for the credit lemma in arrival.md.
Run with python -B arrivals.py. No packages or inputs are needed.
"""
from functools import cache
from math import isqrt

S = 60_000
EPS = S // 30
K = 12


def ceil_ratio(a, b):
    return -(-a // b)


def sqrt_up(n):
    return isqrt(n) + int(isqrt(n)**2 < n)


def check(U, d):
    # Real variables b, c, R and all constants are multiplied by S.
    # Each closed box is either certified in its entirety or split in two.
    assert d % 3 == 0
    threshold = S - d // 3
    radius = sqrt_up(U*S)
    calls = leaves = 0

    @cache
    def gains(B, H):
        # At most i/K probability on this target. Includes choosing zero.
        best = [0]
        p = S-B
        if p <= d:
            return (0,)*(K+1)
        for i in range(1, K+1):
            lo = (p-EPS)*i//K - ceil_ratio(S*H*i*i, 2*K*K*(p-d))
            hi = (p-EPS-2*d//3)*i//K - ceil_ratio(S*H*i*i, 2*K*K*(p+d//3))
            best.append(max(best[-1], min(lo, hi)))
        return tuple(best)

    def prove(b, B, c, C, l, H):
        nonlocal calls, leaves
        calls += 1
        # b <= c and the pair test supply additional bounds.
        c = max(c, b)
        B = min(B, C)
        if c > C or b > B:
            return
        l = max(l, max(0, 2*b-threshold)*max(0, 2*c-threshold)//S)
        if l > H:
            return
        cap = min(radius, B + 2*d//3)
        if b > 0 and b*c > U*S:
            cap = min(cap, ceil_ratio(S*(U-l)*c, b*c-l*S))
        if c > 0 and c*c > U*S:
            t = ceil_ratio(S*l, c)
            cap = min(cap, (t + sqrt_up(t*t+4*S*(U-l)) + 1)//2)
        left, right = gains(B,H), gains(C,H)
        if any(left[i]+right[isqrt(K*K-i*i)] > cap for i in range(K+1)):
            leaves += 1
            return
        width = max(B-b, C-c, 2*(H-l))
        if width <= 2:
            raise ValueError("uncertified box", b, B, c, C, l, H, cap)
        if B-b == width:
            m = (b+B)//2
            prove(b,m,c,C,l,H)
            prove(m,B,c,C,l,H)
        elif C-c == width:
            m = (c+C)//2
            prove(b,B,c,m,l,H)
            prove(b,B,m,C,l,H)
        else:
            m = (l+H)//2
            prove(b,B,c,C,l,m)
            prove(b,B,c,C,m,H)

    prove(-2*d//3, S+d//3, -2*d//3, S+d//3, 0, U)
    return calls, leaves


if __name__ == "__main__":
    for case in [(12000,4800), (11808,6210)]:
        print("certified", case, "calls and nonempty terminal boxes", check(*case))
