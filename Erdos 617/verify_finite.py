"""Produce and check the integer parameter sets from the finite induction.

Run from this folder with Python 3.10+ and a recent stable Rust compiler.
The graph deductions that justify the tests are separate from the program.
"""
from functools import cache
from pathlib import Path
import os
import subprocess
import sys
import tempfile

from verify25 import B, T, ceil, skip_lower, INF, feasible


def parameters(r):
    w = r-1
    N = [0, w]
    tests = []

    def cap(k, n):
        return B(n)-w*(T(n,r)+(k-1 if n>k*r else 0))

    def removal(k, n, s, limit=None):
        tail = floor(k-1,n-s)
        if s<r:
            return B(s)+tail
        u = s-r+1
        W = max(u,w*(u-1))
        L = max(0,n-s-N[k-2])
        tri = n-s-N[k-3]-3 if k>=3 else INF
        price = W
        # Minimum feasible matching size by the Tutte-Berge formula.
        for j in range(1, (s-1)//2+1):
            price = max(price, j*L-B(2*j), min(j*L-j*j,tri))
            if 2*j>=u and any(B(s-1)-B(s-1-i)+B(2*(j-i)+1)>=W
                              for i in range(j+1) if i<j or j>=u):
                break
        # If no minimum root can leave a degree L-1 vertex, missing
        # edges with a minimum endpoint have a stronger pair inequality.
        if (limit is not None and k>=3 and j>=2 and L>=r and W>4):
            upper=limit-B(s)-price
            if B(L)+(L-r)*w+floor(k-2,n-s-L)>upper or (
                    L==r and B(L)+(n-s-L-N[k-3]-1)+floor(k-2,n-s-L)>upper):
                price=max(price,min(tri,2*L-(2 if W>9 and L>=7 else 3)))
        return B(s)+price+tail

    @cache
    def floor(k,n):
        if n>N[k]:
            return INF
        if k==1 or n<=k*w:
            return T(n,k)
        lo = min(max(ceil(n*(s-1),2),removal(k,n,s))
                 for s in range(max(1,n-N[k-1]),n+1))
        return max(lo, certified.get((k,n),0))

    def exclude(k,n,limit):
        for s in range(max(1,n-N[k-1]),2*limit//n+2):
            low = max(removal(k,n,s,limit),ceil(n*(s-1),2))
            if low>limit:
                continue
            other = (B(n)-low)//w
            if n==k*r and other < T(n,r)+k-1:
                q=r
            elif k>=4:
                q=max(1,ceil((3*k-2)*n-2*k*(k-1)*r-2*other,k))
            else:
                q=1
            W=1
            if n-r>N[k-1] or r*(s-1)-B(r)+1+floor(k-1,n-r)>limit:
                W=skip_lower(r,k)
                for h in range(1,k+1):
                    b=h*(r//k)+min(h,r%k)
                    W=max(W,b-B(h+1)+max(0,ceil(h*h-b,3)))
                # When W(U)=2 and r>2k, all independent k-sets outside
                # U use the same point. Count a deletion of r+1 vertices.
                if r>=29 and W==2 and r>2*k and (
                        (r+1)*(s-1)-B(r)-1+floor(k-1,n-r-1)>limit):
                    W=3
            gamma=n-2*r-N[k-2]
            tests.append((k,n,s-r,limit,q,gamma,W))

    certified = {}
    for k in range(2, (r+1)//2):
        exclude(k,k*r+1,min(cap(k,k*r+1),k*B(r)+B(r+1)))
        N.append(k*r-(1+int(r>=17))*int(k==2 and r>=6))
        # Intermediate claims needed by later deletions.
        if r>=12 and k==3:
            exclude(k,k*r,cap(k,k*r))
            N[k]-=1+int(r>=19)
        if 4<=k<(r+1)//2-1:
            extra={5:4*r-7,6:3*r-(5 if r<30 else 0)}.get(k,3*r-4)
            value=cap(k,k*r)+1 if k==4 else k*B(r)+B(r+1)-extra
            if r>=29:value=min(value,cap(k,k*r)+1)
            exclude(k,k*r,value-1)
            certified[k,k*r]=value
            if value>cap(k,k*r): N[k]-=1
            if (r>=24 and k==4) or (r>=30 and k==5):
                assert value>cap(k,k*r)
                exclude(k,k*r-1,cap(k,k*r-1))
                N[k]-=1
    return tests


def main(orders):
    if not __debug__:
        raise ValueError("Enable Python assertions")
    source = Path(__file__).resolve().with_name("finite_rows.rs")
    with tempfile.TemporaryDirectory() as tmp:
        compiler_output = Path(tmp, "rows.exe" if os.name == "nt" else "rows")
        subprocess.run(["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes",
                        str(source), "-o", str(compiler_output)], check=True)
        for r in orders:
            if not 25 <= r <= 32:
                raise ValueError("This program is designed for orders 25 to 32")
            tests = parameters(r)
            print("Checking order", r, "with", len(tests), "parameter sets", flush=True)
            stream = []
            for i,(k,n,a,limit,q,gamma,W) in enumerate(tests):
                if W<3:
                    # No light-double assumption. Use the earlier general tests.
                    print("General pivot test", i, tests[i], flush=True)
                    result = feasible(r,k,n,r+a,limit,q,gamma,W)
                    if result is not None:
                        raise ArithmeticError("Unresolved general case", r, i, result)
                    continue
                stream.append(" ".join(map(str,(i,r,k,n,a,limit,q,gamma,W)))+"\n")
            subprocess.run([str(compiler_output)], input="".join(stream),
                           text=True, check=True)
            print("Passed order",r,"with", len(tests),"parameter sets",flush=True)


if __name__ == "__main__":
    main([int(r) for r in sys.argv[1:]] or [26])
