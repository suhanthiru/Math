# Explicit local spectral exclusion at the four-copy endpoint

28 December 2026. This makes the local-plane part of [spin-neighborhood.md](spin-neighborhood.md) quantitative. The exponents are conservative. The new ingredient is [spin-alignment.md](spin-alignment.md), which permits a restriction on just the opposite factor while keeping all three levels of the factor being tested.

Use $q_n(C)=\sum_S(-1/2)^{|S|}\|\operatorname{Tr}_S C\|_F^2$ on qutrits. For a two-plane $V$ let $\rho_i(V)=\operatorname{Tr}_{\ne i}P_V/2$ be the trace-one local marginal. Define $t(V)=\min_i\lambda_3(\rho_i(V))$, with eigenvalues in decreasing order.

**Theorem.** For a complex four-copy matrix $C$ of rank two with range $V$ and co-range $U$, one has
$$
  \min(t(V),t(U))\le10^{-190}\quad\Longrightarrow\quad q_4(C)\ge0 .
                                                                    \tag{1}
$$
At a stationary negative of the quotient $q_4(C)/\|C\|_F^2$ on rank two, the stronger necessary condition is
$$
                        \min(t(V),t(U))>10^{-94}.                   \tag{2}
$$
The constants apply to **each plane separately**, even for a negative value arbitrarily close to zero. A negative global minimum on the unit rank-at-most-two sphere would be stationary at rank two, since the rank-one sign is strict. The result does not decide the sign away from these local margins.

## 1. Removing one local line

Assume $q_4(C)<0$. Rescale and choose $C=AB^*, A^*A=I_2/2,\ \|B\|_F=1$, so $\|C\|_F^2=1/2$. The same argument can be used on $C^*$. At a site $i$ and a line projection $P$, extended by identities, set
$$
     t=\|PA\|_F^2,\qquad A_0=(I-P)A,\quad C_0=A_0B^*,\qquad
     \epsilon=q_4(C_0).
$$
The qubit decomposition and [the three-copy sign](mixed-wedge.md) give $\epsilon\ge0$. We will prove that
$$
                       t\le10^{-94},\quad\epsilon\le10^{-94}          \tag{3}
$$
is impossible. Indeed if $t\le10^{-190}$, the operator of the quadratic form has norm one, and
$$
        \epsilon \le q_4(C)+(\|C\|_F+\|C_0\|_F)\|PC\|_F
                        \le\sqrt{2t}.
$$
For a stationary point at value $-h<0$, test $q_4+h\|\cdot\|_F^2$ against $C_0-PC$ at $C$. This is a rank-two tangent direction by left scaling. Taking real parts gives equality of the shifted forms at $C_0,PC$. If $t\le10^{-94}$, then $\|C_0\|_F^2\ge1/2-t\ge\|PC\|_F^2$, so $\epsilon\le q_4(PC)\le t$. Thus (3) suffices for both claims.

## 2. Selecting the other local planes

Use the determinant weights $w_j$ in [mixed-wedge.md](mixed-wedge.md). The second largest weight of $A$ exceeds $1/54000$ by [dominant-site.md](dominant-site.md). The weight lost on passing to $A_0$ is at most $2t$, since the two-copy projection defining the weight commutes with the common deletion and $1-(1-t)^2\le2t$. Under (3) the second largest weight of $A_0$ therefore exceeds $1/55000$.

In decreasing order of the weights of $A_0$, select the first $k$ sites as $J$. The rules are as follows.

* If the third weight is less than $10^{-19}$, take $k=2$.
* Otherwise if the fourth weight is less than $10^{-35}$, take $k=3$.
* Otherwise take $k=4$.

The bounds on the least selected weight and the sum of unselected weights are
$$
 \begin{array}{c|cc}
    k& \gamma_k\le\min_{j\in J} w_j(A_0) &
        W_k\ge\sum_{\ell\notin J} w_\ell(A_0)\\ \hline
    2&1/55000& 2\cdot10^{-19}\\
    3&10^{-19}&10^{-35}\\
    4&10^{-35}&0
 \end{array}                                                        \tag{4}
$$
The selected sites can include $i$ or omit it.

At each $j\in J\setminus\{i\}$ take a least eigenvector of the local marginal of $B$ and discard that direction on the $B$ side. The total of the discarded masses measured before projection is at most $10584\epsilon/\gamma_k$ by (1) and (3) of [mixed-wedge.md](mixed-wedge.md), since $A_0$ is restricted at $i$ and $\|A_0\|_{\rm op}^2\le 1/2$.

If $i\in J$, also discard the line $P$ from $B$. At $i$ write the two nonzero rows of $A_0$ as $X,Y$ (one may be zero), and the removed row of $B$ as $B_e$. The matched square has nonnegative energy and the extra column contributes $q_3(XB_e^*)+q_3(YB_e^*)$. Its sum is at most $\epsilon$. Hence the [common-factor estimate](common-factor.md) gives
$$
                   w_i(A_0)\|B_e\|_F^2\le 850\,000\,000\,\epsilon.
$$
This step only uses the two-row case of that estimate.

Let $B_0$ be the result of all selected projections. The projections commute and the squared loss is at most the sum of the individual losses. Thus
$$
 l=\|B-B_0\|_F^2\le 10^9\epsilon/\gamma_k\le10^{-50},\qquad
 Q=q_4(A_0 B_0^*)\le 2\epsilon+l\le 2\cdot10^9\epsilon/\gamma_k .     \tag{5}
$$
To see the second inequality, $q_4(A_0 Z^*)$ is a positive semidefinite form in $Z$ by the restriction at $i$, bounded above by $\|Z\|_F^2/2$. Apply its seminorm triangle inequality and square. No assumption on unrestricted four-copy positivity has entered.

## 3. Entering the verified ball

Apply (1) of [spin-alignment.md](spin-alignment.md) to $A_0,B_0$ with $r=4-k$. The squared norms $a=1-t,b=1-l$ are between $1/2$ and 1. Write $M_k=k6^k/c_{k+1}$ with $c_{k+1}=(k+1)(5/12)^{k-1}/2$. Using $a^2,ab\le1$ gives
$$
 \eta\le \frac{M_k}{\gamma_k}
 \begin{cases}
    5^k(2^{5-k}Q+6 W_k) & k=2,3,\\
    Q & k=4.
 \end{cases}
$$
Insertion of (3)–(5) bounds the three cases by $1.901\cdot10^{-10}$, $1.400\cdot10^{-10}$, $5.734\cdot10^{-11}$, respectively. Each is less than $2\cdot10^{-10}$.

Use the unit selected qubit vector $f$ of the alignment estimate, regarding it as a two-column matrix. Project the spectator rows of $A_0$ onto $f$ and those of $B_0$ onto its spin transform $\hat f$, obtaining $A_*=f\otimes s,\ B_*=\hat f\otimes u$ up to order of factors. By (2) there and the triangle inequality,
$$
 \|A-A_*\|_F\le\sqrt t+\sqrt{2\eta/b}<3\cdot10^{-5},\qquad
 \|B-B_*\|_F\le\sqrt l+\sqrt{\eta/a}<2.1\cdot10^{-5}.
$$
Both projected norms are at most one. Therefore $T=A_* B_*^*$ is within $5.1\cdot10^{-5}$ of $C$ in Frobenius norm and in particular nonzero. The selected matrix $f\hat f^*$ is a two-column alternating product times the fixed local spin, so $T/\|T\|_F$ is a spin-wedge zero, including when $f$ was formed without imposing an isometry. In detail, the alternating product is $f E f^T$, which changes by a nonzero scalar on orthonormalizing its two columns. Dependent columns would have given $T=0$.

By the reverse triangle inequality
$$
 \left\|\frac C{\|C\|_F}-\frac T{\|T\|_F}\right\|_F
       \le 2\sqrt2\,\|C-T\|_F<1/6000 .
$$
This contradicts the [verified spin neighborhood](row-certificate.md). It rules out (3) and proves (1) and (2).

## 4. Verification

Keep the repository directory structure intact. Run Python with assertions enabled, NumPy and python-flint from endpoint. Use only the trusted [Tomar data](https://doi.org/10.5281/zenodo.25668346) at the release hash in the three-copy check. The license is included.

    python -B margin_three.py
    python -B mixed_wedge.py
    python -B integer_tn.py tn3.npz
    python -B verify_row.py
    python -B check_common.py
    python -B check_alignment.py
    python -B check_local_margin.py

The first four commands verify the integer or rational inputs, the fifth checks the constants in the common-factor estimate, the sixth checks the physical alignment formulas, and the last checks the rational arithmetic in this note plus projection and seminorm tests. The numerical controls make no claim to have sampled a negative input. The two-copy trace inequality in the alignment argument is [Proposition 28 in the pinned notes](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1379-L1410).
