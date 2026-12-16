"""Independent exact replay via Boolean-lattice differences of whole-set scores."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def check_replay():
    w = json.loads(Path(__file__).with_name("witness_16_16.json").read_text())
    Q = 1<<w['Q']
    total = w['Nnum']
    coeffs = [0]*8
    contact = cut = 0
    # Evaluate f(A) on subsets and sum (-1)^(|S|-|A|) f(A).
    for n,u,z in w['atoms']:
        G = [[Q]*n for _ in range(n)]
        for (i,j),t in zip(combinations(range(n),2),u):
            G[i][j] = G[j][i] = t
        for m in range(2,n+1):
            weight = z if (n-m)%2==0 else -z
            for A in combinations(range(n),m):
                for x in A:
                    r = sum(G[x][v] == Q//2 for v in A)
                    contact += weight*r*(r-13)*(r-14)
                if m==2:
                    continue
                B = {x:sum(G[x][v] for v in A) for x in A}
                for x,y in combinations(A,2):
                    t = G[x][y]
                    s = weight*(B[x]-B[y])**2
                    cut += s*(Q-2*t)*t**4*(3*Q+4*t)**2
                    for j in range(8):
                        coeffs[j] += s
                        s *= t
    # Matrix congruence using the integer variable T=Q*t.
    for shift,n in [(coeffs,4),([Q*Q*a-Q*b-2*c for a,b,c in zip(coeffs,coeffs[1:],coeffs[2:])],3)]:
        for i in range(1,n+1):
            if determinant([shift[j:j+i] for j in range(i)]) <= 0:
                raise ValueError("principal minor")
    if not (-242329*total*Q**9 < cut*10**8 < -242328*total*Q**9):
        raise ValueError("polynomial cut")
    if contact*7970599831119 != -427590799118092*total:
        raise ValueError("contact cut")
    print("Independent replay passed all 7 leading minors and both cuts")
    print("degree 7",Fraction(cut,total*Q**9))
    print("contact",Fraction(contact,total))


def determinant(a):
    if not a:
        return 1
    return sum((-1)**i*x*determinant([r[:i]+r[i+1:] for r in a[1:]]) for i,x in enumerate(a[0]))


if __name__=="__main__":
    check_replay()
