# How a negative stationary value bounds the local spectra

28 December 2026. The projection argument is analytic. Its application
to the four-copy interval uses the exact certificates listed below.
We use the [partial trace criterion](https://arxiv.org/abs/2310.05726)
and the convention $t=-\alpha$ for qutrit Werner states.

**Four-copy consequences.** For every nonzero complex rank-at-most-two
matrix on four qutrits, with $p=\|C\|_F^2$,
$$
 \begin{split}
 q_{1/2}(C)&>-0.00411464581\,p,\\
 q_{0.497912484228}(C)&>5\cdot10^{-13}p .
 \end{split}                                                       \tag{1}
$$
In particular four copies are undistillable on
$-0.497912484228\le\alpha\le1$. This improves the parameter
in [even-four.md](even-four.md) by $1.250\cdot10^{-9}$.
The endpoint $\alpha=-1/2$ is still unresolved.

## 1. Projecting at a stationary matrix

Write $M=(\mathrm{id}-\operatorname{Tr}(\cdot)I/2)^{\otimes n}$
as a self-adjoint operator in Frobenius space. Its eigenvalues are
$(-1/2)^j$, one for each count of scalar factors. In particular
$B=I-M$ is positive semidefinite. Let $q(C)=\langle C,MC\rangle$.
Suppose a rank-two unit matrix $C=U S V^*$, with orthonormal
frames and $S=\operatorname{diag}(a,b)$, $a\ge b>0$, is stationary
for the Rayleigh quotient of M on rank two at value $-h<0$.
Set $\theta=h/(1+h)$.

If $Y$ has co-range in V, stationarity gives
$\langle Y,BC\rangle=(1+h)\langle Y,C\rangle$. Indeed $C+zY$
has rank two for all sufficiently small complex z. For $q(Y)\ge0$,
Cauchy–Schwarz in B now gives
$$
              (1+h)|\langle Y,C\rangle|^2\le\|Y\|_F^2.
$$
When $\langle Y,C\rangle=\|Y\|_F^2$ it follows that
$$
                      \|Y-C\|_F^2\ge\theta.                       \tag{2}
$$
The same conclusions hold on fixing the range by taking adjoints.
Only the indicated stationarity directions and nonnegativity on
the test matrices Y are needed.

**A missing local level.** Assume the endpoint one copy below.
At any site take an arbitrary rank-one local projection R, extended
by identities. Then $Y=(I-R)C$ has $q(Y)\ge0$. In fact the
compressed local factor $I-|\Omega\rangle\langle\Omega|/2$ on
two rows and three columns is separable. On its two-by-two part it is
the projection off the identity, equal to three times the average
projector of $u\otimes\bar v$ for an orthonormal Haar pair in the
plane. This follows from invariance, trace and zero on the identity.
The third column is an identity contribution. Each resulting
contraction preserves rank at most two, proving the assertion.
Consequently (2) implies
$$
 \boxed{\ \operatorname{Tr}_{\widehat i}(CC^*),
          \ \operatorname{Tr}_{\widehat i}(C^*C)\succeq\theta I_3
                    \quad\text{at every site }i.\ }               \tag{3}
$$
Here and below the partial trace retains $i$. This holds in
particular for four copies by the [three-copy verification](../verification.md).

**One chosen vector.** Now take four copies. For any local line
projection P, let $u=Uc$ for a unit $c\in\mathbb C^2$. Put
$$
  w=VS^{-1}c,\qquad Y=C-(I-P)u\,w^*/\|w\|^2 .
$$
Then $Cw=u$ and $Yw=Pu$. Thus either Y has rank at most one
or its range contains a nonzero vector factoring across the selected
site. The [one-site theorem](one-site.md) gives $q(Y)\ge0$
in both cases. The difference $C-Y$ is orthogonal to Y, and Y
has co-range in V. Hence
$$
 \boxed{ U^*(I-P)U\succeq\theta S^{-2}. }                          \tag{4}
$$
This includes all directions, with the same statement for V.
For example, the largest one-site eigenvalue of any unit $Uc$
cannot exceed $1-\theta\|S^{-1}c\|^2$. Formulas (3)–(4) are
necessary at a stationary negative. The application of (4) requires
the one-site theorem, which uses its own three-copy spectral certificate.

## 2. From (3) and (4) to determinants

Suppose $h\ge H=0.00411464581$. We have $b/a>r=73/100$ in this range.
For ratios through 547/1000 use [euler-ratio.md](euler-ratio.md).
For the extra interval from 547/1000 to 73/100 use the same
first-variation identity and a new pair of rational certificates.
With the notation of that proof, stationarity gives
$A= -hJ$. The new files euler-deep0.npz and euler-deep1.npz
give, with the same list of 50 multipliers at both ends,
$$
                   A+0.00411J>0.0000145,\qquad J>0.15 .
$$
The two quantities are affine in the ratio with frames fixed.
The inequalities hold throughout the interval and contradict
$h\ge0.00411$. The general 547/1000 exclusion remains the one
to use at stationary values closer to zero.

Define
$$
 \theta_0=H/(1+H),\qquad x=(1+r^2)\theta_0/2,\qquad
 l=2\theta_0,\quad s=1/2+4x .
$$
Let $\rho_i=\operatorname{Tr}_{\widehat i}(UU^*/2)$ have descending
eigenvalues $1-t_i,\lambda_{i2},\lambda_{i3}$, and let $P_i$
project onto a leading eigenvector. The following bounds hold.
$$
             \lambda_{i3}\ge x,\qquad t_i\ge l,\qquad
                            \sum_i t_i\ge s.                      \tag{5}
$$
Indeed $CC^*\preceq a^2UU^*$ and $1/a^2\ge1+r^2$, giving the
first bound from (3). Taking half the trace in (4) gives
$t_i\ge\theta_0(a^{-2}+b^{-2})/2\ge2\theta_0$.
Choose a unit vector of U orthogonal to the product of the four
leading eigenvectors. Its expectation of $\sum_i(I-P_i)$ is
at least one, since the sum dominates $I-\prod_i P_i$.
The orthogonal mate in U has expectation at least
$4\theta_0/a^2\ge8x$ by (4). Averaging proves the last bound.

Write $f(t)=(1-t)(t-x)$. If every $t_i\le1/2$, then
$\det\rho_i\ge x f(t_i)$ by minimizing $\lambda_{i2}\lambda_{i3}$
at fixed sum. On $[l,1/2]$ the concave parabola f dominates its chord
$$
             L(t)=(1/2-x)t+(1/2-t)(l-2x),
$$
whose slope is positive. Therefore $\sum_i\det\rho_i\ge4x L(s/4)$.
If some $t_i\ge1/2$, its eigenvalues are in $[x,1/2]$, summing to
one. The minimum product on this polytope is $x(1/2)(1/2-x)$
by concavity of log and the vertices. For each other site the
determinant is at least $x f(l)$, applying the same argument
or the chord. In this case the sum is at least $x(f(1/2)+3f(l))$.
The identical estimates apply to the co-range. Thus the D of
[even-four.md](even-four.md) satisfies
$$
            D\ge4x L(s/4)>0.0008088012 .                          \tag{6}
$$

## 3. Two scalar comparisons

Use $P_j$ for sector masses, independent of the projections in
the preceding section. Copy the rows $a_0,b_0,d_0$ from the
interval proof of [even-four.md](even-four.md), including its
$1/75000$ comparison. For $c(t)_j=(1-3t)^j$, solve
$$
  c(t)=A_t a_0+B_t b_0+C_t d_0+g_t{\bf1}+k_t e_4,\qquad
  m_t=B_t/16+C_t/32 .
$$
In particular $q(C)\ge g_{1/2}+m_{1/2}D$ on unit inputs.
At a global minimum at or below $-H$, rank one is impossible by
strict positivity, so the preceding stationary argument applies.
Substituting the first lower bound of (6) gives
$$
                  g_{1/2}+4m_{1/2}x L(s/4)+H>3.9\cdot10^{-12}.
$$
This contradiction proves the first assertion of (1) by compactness.

For $T=0.497912484228$, take $\epsilon=0.0052525$.
All four differences $v_T-\epsilon v_{1/2}$ for
$v=A,B,C,k$ are positive. Subtract the two **row identities**,
retaining nonnegative coefficients on all three certified rows and
on $P_4$. For unit C the result is
$$
 q_T(C)\ge\epsilon q(C)+g_T-\epsilon g_{1/2}
           >g_T-\epsilon(g_{1/2}+H)>5\cdot10^{-13}.
$$
This proves (1). Smaller nonnegative parameters follow by
expansion with identity slots and padding lower-copy tests by
off-diagonal units. At negative t each factor is positive semidefinite.

## Verification

Run the following in this directory with assertions enabled.

    python -B deep_euler.py
    python -B projection_floor.py
    python -B check_projection_floor.py

The first script replays the two new files twice with independent
index contractions, using NumPy and python-flint and the Euler
verifiers. The second uses standard Python fractions, the sector
scripts and the earlier signed JSON inputs. It checks all scalar
comparisons and the five entries of the last row identity. The third checks
the geometric identities numerically with NumPy. It tests neither
stationarity nor existence of a negative value.

The earlier certificates and replay instructions are in [even-four.md](even-four.md), [euler-ratio.md](euler-ratio.md), [one-site.md](one-site.md), [bell-proof.md](bell-proof.md) and [verification.md](../verification.md).
