# Sharp block-positive bounds with one prescribed marginal

28 December 2026. The application below excludes a negative Werner test
whenever one antisymmetric slice has at most one negative eigenvalue.
It also bounds how large the **second** negative eigenvalue must be.
The slice estimates require only the endpoint one copy lower. In
particular they apply to every four-copy qutrit witness, including
nonstationary ones. They leave the unrestricted endpoint open.

## 1. Exact support function

A Hermitian matrix $R$ on $A\otimes B$ is block positive if its
quadratic form is nonnegative on every product vector. Fix a positive
semidefinite $\rho$ on $A$ and prescribe $\operatorname{Tr}_B R=\rho$.
Assume $\dim B\ge 2$. For a vector $\xi$ on $A\otimes B$, let
$d_1\ge d_2\ge\ldots\ge0$ be the **squares** of the Schmidt coefficients
of $(\sqrt\rho\otimes I)\xi$, and put $s=\sum_{j>1}d_j$. Then
$$
 \boxed{\quad
 \min_R \langle \xi,R\xi\rangle=
 \begin{cases}
  -2\sqrt{d_1s},&d_1\ge s,\\
  -(d_1+s),&d_1\le s .
 \end{cases} \quad}                                               \tag{1}
$$
Even restricting $R$ to partial transposes of sums of pure
Schmidt-rank-at-most-two projectors gives the same minimum.

First reduce to marginal $I_A$. If $e\in\ker\rho$, the positive
matrix $\langle e|R|e\rangle_A$ has zero trace and vanishes. For
each $b$ the positive matrix $\langle b|R|b\rangle_B$ therefore
kills $e$, and polarization in $b$ gives $R(e\otimes B)=0$.
Conjugate on the support by $\rho^{-1/2}\otimes I$, replacing
$\xi$ by $(\sqrt\rho\otimes I)\xi$. Conversely, congruence by
$\sqrt\rho\otimes I$ sends every block-positive choice with identity
marginal back to an allowed matrix. We can work on the full $A$
when the marginal is the identity, extending on unused directions by
an identity times any unit-trace rank-one projector on $B$.
If $\rho=0$ both sides of (1) are zero.

In Schmidt coordinates write the transformed vector as
$v=\sum_{i=1}^r\sqrt{d_i}|ii\rangle$.
For $0<t\le1$ put $t_1=t,\ t_i=1/t$ for $i>1$.
On the Schmidt support consider
$$
       vv^*+\operatorname{diag}(t_i d_i)\otimes I_B .              \tag{2}
$$
This is separable. To see it, take independent uniform cube roots of
unity $z_i$, put $c_i=\sqrt{t_i}$, and average the product projectors of
$$
   \left(\sum_i\sqrt{d_i c_i}\,z_i |i\rangle\right)\otimes
   \left(\sum_j c_j^{-1/2}\bar z_j |j\rangle\right).
$$
The average is $vv^*+\sum_{i\ne j}d_i c_i/c_j\,|ij\rangle\langle ij|$.
Here $c_i/c_j\le t_i$ for $i\ne j$, since $t_i t_j\ge1$.
The residual diagonal terms are nonnegative product projectors.
Pairing (2) with the normalized block-positive matrix yields the
lower bound $-td_1-s/t$. Minimize the cost over $0<t\le1$.
Use $t=\sqrt{s/d_1}$ if $0<s<d_1$, $t=1$ if $s\ge d_1$,
and a limit for $s=0$.

For attainment suppose first $s>0$, and use partial transpose on
$B$ in the displayed basis. If $d_1\ge s$, form the sum of the
projectors of
$$
        \sqrt{d_j/s}\,|1j\rangle-|j1\rangle,\qquad j>1 .
$$
This sum has identity first marginal on the Schmidt support. After
partial transpose the expectation on $v$ is $-2\sqrt{d_1s}$.
If $d_1\le s$, choose weights $p_{ij}=p_{ji}\ge0$ with zero
diagonal and $\sum_j p_{ij}=d_i$. Such weights come from dividing
a circle of circumference $\sum_i d_i$ into consecutive intervals
of lengths $d_i$. Let $p_{ij}$ be the length in interval $i$
carried into interval $j$ by a half-turn. No interval overlaps
itself in positive length and the half-turn is an involution.
Now use, before partial transpose, the projectors of
$$
        \sqrt{p_{ij}/d_i}\,|ij\rangle-
        \sqrt{p_{ij}/d_j}\,|ji\rangle,\qquad i<j .
$$
Again the marginal is the identity. The expectation after partial
transpose is $-2\sum_{i<j}p_{ij}=-(d_1+s)$.
In either case fill unused rows as above. For rank at most one choose
a product operator with second factor orthogonal to the second support
of $v$. This finishes (1).

## 2. Sharp eigenvalue and operator bounds

Write $p_1\ge p_2$ for the largest two eigenvalues of $\rho$,
padding by zero. Then
$$
                    R\succeq -\sqrt{p_1p_2}\,I .                   \tag{3}
$$
For a unit $\xi$ write $X$ for its coefficient matrix. Put
$u=\|X^*e_1\|^2$ for a top eigenvector $e_1$ of $\rho$.
The eigenvalues $d_i$ are those of $X^*\rho X$ with zero padding,
so $d_1\ge p_1 u$ and $d_1+s\le p_1u+p_2(1-u)$.
The cost bound for any $t$ in Section 1 therefore gives
$$
  -\langle \xi,R\xi\rangle\le t^{-1}(d_1+s)-(t^{-1}-t)d_1
                  \le t p_1u+t^{-1}p_2(1-u).
$$
Take $t=\sqrt{p_2/p_1}$, or a limit when $p_2=0$.
For $p_2>0$ equality in (3) is attained by the partial transpose
of the projector of $\sqrt{p_1}|11\rangle+\sqrt{p_2}|22\rangle$,
plus product terms for the other eigenvectors of $\rho$. The test
vector is $(|12\rangle-|21\rangle)/\sqrt2$. For $p_2=0$ a product
with a rank-one factor on $B$ attains zero.

More generally, for $Y\succeq0$ on $A$ and invertible $\rho$,
the inequality $R+Y\otimes I_B\succeq0$ holds for **every** such
$R$ precisely when the two smallest eigenvalues of
$\rho^{-1/2}Y\rho^{-1/2}$ have product at least one
($\dim A\ge2$). Normalize to $\rho=I$ and diagonalize $Y$.
For the sufficiency use (1) with $t=\min(1,\lambda_{\min}(Y))$.
If the first coordinate corresponds to its least eigenvalue then
$d_1\ge\|X^*e_1\|^2$, so the cost is bounded by
$\langle \xi,(Y\otimes I)\xi\rangle$. For necessity use the
embedded two-dimensional swap with the remaining rows filled by
product terms. On $|12\rangle,|21\rangle$ the resulting matrix
has the two smallest eigenvalues of $Y$ on the diagonal and ones
off the diagonal.

The coarser trace-only estimate
$\lambda_{\min}(R)\ge-\operatorname{Tr}(R)/2$ follows at once.
For the trace bound and its equality case see
[Song and Chen, Lemma 8 and Theorems 10–11](https://arxiv.org/pdf/2508.11308).
The present arguments prescribe a full marginal and include explicit
extremizers. No priority claim is made.

## 3. A test at any one Werner site

Let $C$ have rank at most two, and set
$q_n(C)=\sum_J(-1/2)^{|J|}\|\operatorname{Tr}_J C\|_F^2$.
Assume nonnegativity of $q_{n-1}$ on rank at most two.
At any site form the blocks $C_{ij}$ and put
$$
 Q_{ij,kl}=b_{n-1}(C_{ij},C_{kl}),\quad R=Q^{\Gamma_B},\quad
 S=\operatorname{Tr}R,\quad A=P_- R P_-|_{\wedge^2},\quad
 P_-=(I-F)/2,
$$
where $b$ is the polarization, conjugate-linear first, and $F$
is the local swap. As in [resolved-minors.md](resolved-minors.md),
$R$ is block positive because the product tests are lower-copy
forms on row and column contractions. In particular $S\ge0$.
On a qutrit let $a_1\le a_2\le a_3$ be the eigenvalues of the
three-dimensional compression $A$. For each of the two marginals
of $R$ take the geometric mean of its largest two eigenvalues, and
let $g$ be the smaller of these two means. Then
$$
 \boxed{\quad
 q_n(C)= S-\tfrac12\operatorname{Tr}(FR)
          =S/2+\operatorname{Tr} A
          \ \ge\ S/2-g+a_2+a_3 .\quad}                            \tag{4}
$$
This follows by (3) applied on both sides, since $a_1\ge -g$.
In particular $S/2-g\ge0$. Any negative matrix must satisfy at
**every** site
$$
        a_2<-\tfrac12(S/2-g),\qquad a_2+a_3<-(S/2-g).
$$
This requires two negative directions in the antisymmetric compression,
and hence in $R$ itself. Even when $a_2<0$, (4) excludes negativity
if $a_2+a_3\ge g-S/2$.

For four copies, if $a_2\ge0$ and $q_4(C)=0$, one has
$S/2=g$. Both marginals are singular, since the sum of their top two
eigenvalues must be their trace. A null vector $x$ in one marginal
forces the form on $x\otimes y$ to vanish for every $y$, with the
parties exchanged as appropriate. In particular there is an aligned
zero. Thus every nonzero equality case in this class is a spin wedge
by [slice-kernels.md](slice-kernels.md). This uses the established
three-copy theorem and its classification.

At a stationary first zero with $t=1/(2+s)\le1/2$, use the
same notation for the lower-copy form at $t$. If $S>0$, let
$p_1\ge p_2\ge p_3=r$ be the eigenvalues of the common marginal
divided by $S$. By [resolved-minors.md, Section 3](resolved-minors.md)
the least eigenvalue of $A$ is $-(1+s)(1/2-r)S$. Thus
$$
 (1+s)(1-2r)\le 2\sqrt{p_1p_2},\qquad
 (p_1-p_2)^2\le [r-s(1-2r)] [2-3r+s(1-2r)] .                     \tag{5}
$$
In particular, equality at the floor $r=s/(1+2s)$ forces
$p_1=p_2$. These are necessary conditions only.

## 4. Limits and reproduction

Two negative eigenvalues really occur. On two copies take
$C=|00\rangle\langle00|-vv^*/4$, $v=|11\rangle+|22\rangle$.
On the first site the two marginals are
$\operatorname{diag}(1/2,3/32,3/32)$.
The antisymmetric spectrum is $(-1/8,-1/8,3/32)$,
so even $a_2+a_3$ can be negative. Nevertheless (4) gives
$5/16-\sqrt3/8>0$ and direct evaluation gives $3/16$.
Tensoring with two rank-one dyads $|0\rangle\langle1|$
gives the same numbers for four copies at that site. This example
shows why it would be insufficient to prove the at-most-one condition
at a preassigned site.

Run with Python, NumPy and assertions enabled.

    python -B check_marginal.py

The test uses exact rational arithmetic for the circular weights and
separate complex floating-point checks of the product decomposition,
the extremizers, the operator criterion and the three-dimensional
antisymmetric compression. The mathematical arguments above are
independent of numerical calculations.
