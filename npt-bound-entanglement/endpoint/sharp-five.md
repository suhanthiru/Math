# Four-copy qutrit Werner bound through $t=0.499999999$

28 December 2026. Computer-assisted result with explicit arithmetic bounds. The state is proportional to $I-tF$, so $t=-\alpha$. Let $C$ be any complex matrix of rank at most two on $(\mathbb C^3)^{\otimes4}$, $p=\|C\|_F^2$ and $q_t=\sum_{J\subseteq[4]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2$. Then
$$
 \boxed{q_{1/2}\ \ge -\frac{113}{456500000000}p,\qquad
 q_t>2\cdot10^{-12}p\quad (p>0,\ -1\le t\le0.499999999).}
$$
In particular the state is four-copy undistillable on $-0.499999999\le\alpha\le1$. The endpoint estimate permits a negative value with magnitude at most $2.476\cdot10^{-10}p$. The sign at the endpoint and the arbitrary-copy question remain open here.

## Certificate and proof

Use the minimum, gauge and equations (2) of [five-replica-bound.md](five-replica-bound.md). Use (3) there with the addition
$$
 B_5\ \longleftarrow\ B_5+b_0 C_b^*(P_1^*U_1+P_3^*U_3).
$$
The added matrices are negative Grams on aaaA and aaAA as in [two-extra-cuts.md](two-extra-cuts.md). Their joint expectation is nonpositive because $C_b X_5=P_a^{\otimes4}/\sqrt{162}$. **Set the offset in that note to zero.** All coefficients, including the scale, are defined by the 18 files in five-sharp. Replace (4) by the tests below. Each decimal in the bound column is rational.

| Matrix | Direction | Computed upper bound before the frame metric, rounded up | Bound used after the frame metric |
|---|---|---:|---:|
| $A_{\rm small}$ | upper | 0.035510 | 0.036 |
| $A_{\rm wide}$ | upper | 0.780001 | 0.79 |
| $H$ | upper | 0.050121 | 0.051 |
| $-B_5$ | upper | $4.978\cdot10^{-11}$ | $z=113/10^{12}$ |

The replay checks 102 four-replica and 204 five-replica blocks using [the local representation and frame argument](replay-five.md) and [the split arithmetic estimates](split-arithmetic.md). At the worst final block the candidate shift, accumulated error bound and Cholesky defect allowance are below $1.834\cdot10^{-11}$, $3.144\cdot10^{-11}$ and $1.079\cdot10^{-14}$, respectively. The verified upper bound includes roundoff in combining these terms.

If a negative minimum of $q_{1/2}/(2p)$ exists, denote it by $-\mu$. The wide inequality gives $\mu\le z/(1-0.79-0.051)=113/159000000000<0.002096256$. The interpolation of $L_i,D_i$ in the small inequality therefore gives $2\mu\le 2z/(1-0.036-0.051)=113/456500000000$. Both steps are the elimination argument immediately following (4) in the five-replica note. For $0\le t\le1/2$, [the integer graded certificate](graded-four.md) then gives
$$
 q_t\ge (1-t)^3(1-2t)p+16t^4q_{1/2}
       \ge \big[(1-t)^3(1-2t)-16t^4(2.48\cdot10^{-10})\big]p.
$$
The bracket decreases with $t$. Its value at $499999999/10^9$ exceeds $2\cdot10^{-12}$ by rational arithmetic. For $t\le0$, $q_t\ge p$ directly.

## Replaying this result

Run from the endpoint directory with [five-sharp](five-sharp) alongside the scripts. Use the environment and the arithmetic model in [replay-five.md](replay-five.md). The earlier certificate directories and offset are unnecessary. Run only these two entry points with assertions enabled.

    $env:OPENBLAS_NUM_THREADS = '1'
    $env:MKL_NUM_THREADS = '1'
    python -B verify_graded.py
    python -B verify_sharp5.py

The check here used Python 3.12.10, NumPy 2.5.4, SciPy 1.18.1 and python-flint 0.9.0. The logs are sharp_graded.log and verify_sharp5.log. The large pass took about 18 minutes with one BLAS thread. The optional diagnostic writeout argument to bounded saved intermediate arrays separately in the original run. It has no effect on the inequalities. Diagnostic main sections in imported helpers may reference earlier datasets and are unnecessary for replay.

The numerical search that suggested these coefficients terminated with an abnormal line search after 461 evaluations, followed by one final evaluation. Its reported residual was about $5.04\cdot10^{-12}$. This is provenance only. The proof uses the stored dyadic numbers, Gram signs and independent bounds in the replay. No priority claim is intended.


An optional [arithmetic check](audit_split_local.py) compares the split products, leading grid terms and Gram estimates against exact fractions on 24 small test inputs. It also checks the final rational margin. These tests supplement the full replay.
