# Singular ratios at a first crossing and at a stationary point

28 December 2026. Four qutrit copies, $\alpha=-1/2$. All matrices and vectors may be complex. Use
$$
 M=(\mathrm{id}-\tfrac12\operatorname{Tr}(\cdot)I)^{\otimes4},
 \qquad q(C)=\langle C,MC\rangle,\qquad \mu=3/100000.
$$
For $C\ne0$ of rank at most two let $r=\sigma_2/\sigma_1$ with zero padding.

**Theorem.** The strict inequality $q(C)>\mu\|C\|_F^2$ holds in each of the following cases.

1. $r\le473/1000$, with no further hypothesis.
2. $r\le547/1000$ and $C$ is stationary for $q/\|\cdot\|_F^2$ on the rank-two manifold.

In particular if the unrestricted endpoint minimum is negative, every Frobenius-normalized global minimizer has ratio above $547/1000$. Part 2 does not exclude a nonstationary negative matrix in the additional interval.

## Frame variations

By scaling write $C=X S Y^*$, where $X,Y$ have orthonormal columns $x_i,y_i$, $S=\operatorname{diag}(1,r)$, and $0<r<1$. Write $Z=MC$. At a stationary choice of frames for fixed $r$ one has
$$
               Z y_i=\theta_i x_i,\qquad Z^* x_i=\theta_i y_i,\qquad
               \theta_i\in\mathbb R.                                      \tag{1}
$$
Indeed variations of $X$ into its orthogonal complement force $(I-XX^*)ZY=0$, since $S$ is invertible. The analogous identity holds on the right. Variations by skew-Hermitian two-by-two matrices show $T S$ and $T^* S$ are Hermitian for $T=X^* ZY$. Thus $T$ commutes with $S^2$, so it is diagonal with real entries. Now $q(C)=\theta_0+r\theta_1$, and the derivative with respect to $r$ at fixed frames is $2\theta_1$.

For $a=233/500$, [the conditional tests](ratio-maps.md) give $q(C)>59/10^6>\mu(1+a^2)$ throughout $0\le r\le a$, with $\sigma_1=1$. Suppose part 1 fails and take the first $r$ where the minimum of $q(C)-\mu(1+r^2)$ over frames is zero. This choice exists by compactness and continuity. The minimizing frames satisfy (1), and their fixed-frame left derivative is nonpositive. It follows that
$$
               (\theta_0,\theta_1)=\mu(1,r)+\tau(-r,1),\qquad \tau\le0.   \tag{2}
$$
In part 2 stationarity in the ratio gives instead, with $\lambda=q(C)/(1+r^2)$,
$$
              (\theta_0,\theta_1)=\lambda(1,r).                             \tag{3}
$$

## Testing the two equations

Use the colors, averaging, permutations and 426 real moments of [ratio.md](ratio.md). The permutation with destination list $p$ sends ket slot $j$ to bra slot $p(j)$. Let $z_i$ be the vector of color $i$, in order $x_0,x_1,y_0,y_1$. Use $P=(I-F/2)^{\otimes4}$. For each test choose a spectator color $d$, two sorted bra colors $v=(v_0,v_1)$, column $i=0,1$, and $h=0,\ldots,4$. Keep the choices satisfying
$$
             \operatorname{charge}(d,0,2+i)
                     =\operatorname{charge}(v_0,v_1,2).
$$
There are 50 such choices in lexicographic order. Write $U_h$ for the operator swapping slots 0 and 1 on the last $h$ physical sites, acting on the first two replicas. Let $H$ be the following average, taken separately for each choice,
$$
 \sum_{j=0}^1 r^j
 \big\langle z_{v_0}\otimes z_{v_1}\otimes y_j,\,
     (U_h\otimes I)(I\otimes P)(z_d\otimes x_j\otimes y_i)\big\rangle .
                                                                    \tag{4}
$$
Let $L$ be the corresponding average of
$\langle z_{v_0}\otimes z_{v_1}, U_h(z_d\otimes x_i)\rangle$,
implemented with an extra identical unit vector $y_i$ on ket and bra. By the dyad polarization, contraction with $y_j$ in (4) gives $M(x_j y_j^*)y_i$ in the middle slot. Therefore $H=\theta_i L$ at (1). This identity survives averaging. The exchange of $X,Y$ uses the second equation in (1), and the simultaneous phase changes preserve each retained test.

For a fixed real list $w$ of 50 multipliers set
$$
  A(r)=\sum w H,\qquad D_i=\sum_{\text{column }i} w L,\qquad
  J(r)=D_0+rD_1,\qquad K(r)=D_1-rD_0 .
$$
For any fixed frames all three functions $A,J,K$ are affine in $r$. The exact checks below establish the following bounds for **all** frames, independently of (1). The displayed positive lower bounds are rounded down.

| Files, one common $w$ per pair | Interval | $A-\mu J$ | Other bound |
|---|---:|---:|---:|
| euler-a.npz, euler-b.npz | $[a,473/1000]$ | $1.09\cdot10^{-6}$ | $K\ge 2.28\cdot10^{-8}$ |
| euler-c.npz, euler-d.npz | $[a,547/1000]$ | $1.44\cdot10^{-5}$ | $J\ge 1.75\cdot10^{-7}$ |

By (2), at a first crossing $A-\mu J=\tau K\le0$, contradicting the first row. At (3) one has $A-\mu J=(\lambda-\mu)J$, so the second row gives $\lambda>\mu$. This proves both conclusions.

## Verification

Each endpoint of an interval has its own nonnegative Gram multipliers, including the conditional tests from [ratio-maps.md](ratio-maps.md) using the previously verified [Tomar bound](../verification.md) at $t=4979/10000$. The Euler list $w$ is stored as multipliers divided by $2^{h_0+10}$, where $h_0$ is the scalar bits in the file. The programs check that the two lists agree exactly within each interval. To bound $A-\mu J$ subtract the paired Gram tests, use the constant term and subtract the absolute values of all other nonzero moment coefficients. For $J$ or $K$ just apply that estimate directly. Affineness fills the intervals. Both replays include both endpoints, with complete fractions in cover_euler.log and audit_euler.log.

From this directory with Python 3, NumPy, python-flint and assertions enabled, use

    python -B cover_maps.py
    python -B audit_maps.py
    python -B cover_euler.py
    python -B audit_euler.py

The second Euler implementation constructs each destination list for (4) directly. The first computes it by composing the two local permutations. The [prior replay](../verification.md) checks the additional four-copy input. No numerical feasibility assumption enters the proof.
