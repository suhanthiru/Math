# Why the two-copy separability theorem needs extra structure to iterate

Write $R=I-F_3/2$ for the qutrit Werner numerator, $F_m$ for
the swap, $\Omega_m=\sum_i|ii\rangle$, $\Phi_m=\Omega_m\Omega_m^*$,
and $\phi_m=\Phi_m/m$. Partial transpose on Bob is denoted by
$\Gamma$. The pair $P=R^{\otimes2}$ has a separable compression
to any plane on either side, with a quantitative identity subtraction
as in [one-sided.md](one-sided.md).

**Obstruction.** There is a positive operator $Y$ on
$\mathbb C^9\otimes\mathbb C^9$ with all the following properties.

* It is swap invariant, has both marginals $(25/4)I$ as for $P$,
  and satisfies $I/4\preceq Y\preceq(9/4)I$.
* Every plane compression on either side is separable after subtracting
  $(25/876)I$ on the compressed space. This uniform coefficient is
  greater than $8/297$, the maximum allowed by the expression
  $(4/11)(\det\rho_1+\det\rho_2)$ for two qutrit marginals.
* $Y^\Gamma$ is strictly positive. Both $Y$ and $Y^\Gamma$
  have Schmidt number two.
* Nevertheless $(Y\otimes P)^\Gamma$ has a negative rank-two
  test of squared norm 18 and value $-125/292$.

This rules out an argument using just these properties of one pair.
**The auxiliary operator differs from $P$. There is no negative
witness here for four identical Werner copies.**

## 1. A family of activators

Use a qubit $Q$ and a $d$-level system $D$ on each side, with
$d\ge3$. Write products grouped by system in the formulas. For
$0<\gamma\le1/6$, put
$$
 X=(I-F_2/2)\otimes I_{d^2}+\gamma F_2\otimes F_d,\qquad
 X^\Gamma=(I-\phi_2)\otimes I_{d^2}+\gamma\Phi_2\otimes\Phi_d.      \tag{1}
$$
Plainly $X\succ0$ and $X^\Gamma\succeq0$. Symmetric PPT
activators have a history, including
[Vollbrecht and Wolf](https://arxiv.org/abs/quant-ph/0201103).
The second expression is an instance of the general two-sector
construction in [Huber, Lami, Lancien and Müller-Hermes, Section III](https://arxiv.org/pdf/1802.04975#page=5).
The issue here is whether every compression onto a local qubit can be
separable while activation still occurs. In the language of
[Devendra, Mallick and Sumesh](https://arxiv.org/abs/2105.14991)
such local compressions give the 2-entanglement-breaking property of
the corresponding Choi maps.

Take any positive $\tau$ whose partial transpose is negative on
$v=\sum_{j=1}^d x_j\otimes y_j$. The following vector has Schmidt
rank at most two across the two parties.
$$
 \xi=\sum_{a=0,1}
        \Big(\sum_j |a,j\rangle\otimes x_j\Big)\ \otimes\
        \Big(\sum_k |a,k\rangle\otimes y_k\Big).
$$
Contraction with $I-\phi_2$ kills its qubit part. Contraction
with $\Omega_2^*\otimes\Omega_d^*$ gives $2v$. Hence
$$
     \langle \xi|(X\otimes\tau)^\Gamma|\xi\rangle
                       =4\gamma\,\langle v|\tau^\Gamma|v\rangle<0. \tag{2}
$$
For $\tau=R$ take $v=\Omega_3$. The Werner factor is
one-copy undistillable by the rank-two trace inequality, so this also
proves entanglement of $X$. A separable additional factor would
give a sum of nonnegative contractions.

## 2. Every local plane compression of (1) is separable

It suffices to prove this for $X^\Gamma$ compressed on Alice,
since the other formulations follow by partial transposition and
exchange. Let $U:\mathbb C^2\to Q\otimes D$ be an isometry and let
$w=(U^*\otimes I)\Omega_{2d}$, where $\Omega_{2d}$ is written
as $\Omega_2\otimes\Omega_d$ in the grouping of (1). Use a
Schmidt basis at Bob's $D$ system so
$w=\sum_j v_j\otimes e_j$, with $v_j\in\mathbb C^2\otimes Q$
pairwise orthogonal. Define
$$
 Z=\sum_j v_jv_j^*,\qquad H=I_4-Z/2,\qquad
 \lambda_j=\|v_j\|^2,\qquad \sum_j\lambda_j=2 .
$$
The compression is $H\otimes I_d+\gamma ww^*$. Indeed $Z$
is the compression of $\Phi_2$ tensored with identity on Alice's
$D$. Writing $g$ for transposition on Bob's qubit,
$Z^g$ compresses $F_2$ tensored with identity, so
$\|Z^g\|_{\rm op}\le1$ and $H^g\succeq I/2$.

Take independent uniform cube roots of unity $u_j$. Put
$u=\sum_j u_j e_j$, $v(u)=\sum_j\bar u_j v_j$,
$L(u)=v(u)v(u)^*-Z$. The following is an exact decomposition.
$$
\begin{split}
 H\otimes I_d+\gamma ww^*
  ={}&\sum_j (H/3+\gamma v_jv_j^*)\otimes e_je_j^*\\
     &+\mathbb E_u[(2H/3+\gamma L(u))\otimes uu^*].               \tag{3}
\end{split}
$$
The second line restores the off-diagonal terms of $ww^*$ since
the phases on $v(u)$ and $u$ are opposite.

For positivity of the second two-qubit operator, observe
$-2H\preceq L(u)\preceq2H$. In the orthonormal directions of
the nonzero $v_j$'s, each off-diagonal entry of $L$ has
modulus $\sqrt{\lambda_i\lambda_j}$. Bound the two terms of a
pair in its quadratic form by
$\lambda_j|z_i|^2+\lambda_i|z_j|^2$. The sum gives diagonal
coefficients $2-\lambda_i$. On the perpendicular space $L=0$.
Thus the two types of two-qubit terms in (3) are positive.

The partial transpose of a pure two-qubit dyad of trace $t$ is
bounded below by $-t I/2$, from its two Schmidt coefficients.
Here the traces are $\lambda_j\le2$ and $\|v(u)\|^2=2$.
Consequently the first two-qubit terms after $g$ are bounded below
by $(1/6-\gamma)I$, and the second by
$(1/3-2\gamma)I$. Both bounds are nonnegative. The
[two-qubit PPT criterion](https://arxiv.org/abs/quant-ph/9605038)
gives separability of these two-qubit terms. The last factor in
each summand belongs to Bob, proving the assertion.

## 3. Schmidt numbers

For $0<\gamma\le\min(1/6,3/(2d))$, $X$ has Schmidt number two.
Split on the symmetric and alternating qubit projections.
The corresponding operators on $D$ are
$I/2+\gamma F_d$ and $3I/2-\gamma F_d$. Both are positive
Werner operators with nonnegative swap expectation, hence separable.
Indeed normalized Werner operators are determined by the swap
expectation, and every expectation in $[0,1]$ is obtained by
twirling a product. The qubit terms have Schmidt number at most
two, and (2) excludes one.

For all $0<\gamma\le1/6$, $X^\Gamma$ has Schmidt number
$\lceil d/2\rceil$. For the lower bound, in any decomposition
each vector, reshaped to a matrix $M$, has partial trace
$\operatorname{Tr}_Q M$ proportional to $I_d$ by (1). At
least one has nonzero proportionality factor, and a sum of the two
diagonal blocks of a rank-$r$ matrix has rank at most $2r$.
This is the support argument underlying the high-Schmidt-number
construction cited above.

For the matching upper bound take
$M=\sum_{j=0}^{\lceil d/2\rceil-1}u_j u_j^*$, where
$u_j=|0,2j\rangle+|1,2j+1\rangle$, omitting an out-of-range
second term. Twirl its vectorized dyad by independent unitaries
on the qubit and on $D$, using their conjugates on Bob.
Let index 1 denote $\phi$ in that system and index 0 its
complement. With $b=d\bmod2$, the sector traces are
$$
  p_{11}=d/2,\quad p_{10}=0,\quad
  p_{01}=b/(2d),\quad p_{00}=3d/2-b-b/(2d).
$$
These follow from $\operatorname{Tr}_Q M=I_d$,
$\operatorname{Tr}_D M=\operatorname{diag}(\lceil d/2\rceil,\lfloor d/2\rfloor)$
and $\|M\|_F^2=2d-b$. Subtract $4\gamma$ times this twirl
from $X^\Gamma$. Only sectors 01 and 00 remain, with traces
$a=3-4\gamma p_{01}$ and $c=3(d^2-1)-4\gamma p_{00}$.
Here $c\ge(d-1)a\ge0$, since $4\gamma p_{00}\le d$.
The remainder is a product of the normalized $I-\phi_2$ and
an isotropic operator with normalized $\phi_d$ expectation
$a/(a+c)\le1/d$. Both are separable by twirling products with
conjugate unitaries, which realizes the full interval $[0,1/d]$
in dimension $d$. The twirl of the dyad has Schmidt number at
most the rank of $M$, proving the bound.

## 4. Matching size and quantitative bounds

Use $d=3,\ \gamma=1/6$. In each local $\mathbb C^9$ embed
$Q\otimes D$ as the first six coordinates. On their product set
$Y=(125/146)(X+I/30)$ and on the orthogonal complement set
$Y=(125/146)(73/90)I$, with zero cross terms. Its marginals are
$(25/4)I_9$ by direct trace. Its least and greatest eigenvalues
are $275/876$ and $425/292$. The operator $Y-(25/876)I$
has separable plane compressions by (3), since a compression that
cuts across the two summands restricts on the first summand to a
map of rank at most two and the complementary projection is separable.
The bound $8/297$ follows from $\det\rho_i\le1/27$. Both Schmidt
numbers stay at most two under this padding and the positive noise.

Use $x_j=y_j=e_j$ in (2). The squared norm is 18 and
$\langle\Omega_3|R^\Gamma|\Omega_3\rangle=-3/2$. Identity noise
adds $(1/30)\cdot2\operatorname{Tr} R=1/2$, so the value is
$(125/146)(-1+1/2)=-125/292$. Inserting an extra Werner factor
and testing it on $|0\rangle\otimes|1\rangle$ preserves both
value and norm. This proves the obstruction and entanglement after
padding, hence both stated Schmidt numbers are exactly two.

Run `python -B check_activation.py` with NumPy. The script evaluates the
two padded witnesses with integers and rational scaling, checks 72
complex phase decompositions at dimensions 2, 3, 4 and 6 with tolerance
$10^{-10}$, and tests the sector formulas for dimensions 3 through
40. The general statements follow from the argument above.

An independent coordinate calculation in activation_direct.py checks both marginals and the exact witness value, and numerically checks positivity after partial transpose.
