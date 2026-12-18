# Combining different arrival thresholds

**Research draft, 17 December 2026.** Use the notation of Sections 4–7 of [joint payments](joint.md) and the reservation in Section 4 of [the light-row argument](pressure.md). This strengthens the list estimates there without changing the light-row thresholds.

## 1. A single condition for a family of claims

For a fixed target row $i$, write $\delta=\delta_i$, $F=F_i$ and
$$
                         r(y)=n_i(y)-\delta-\rho .
$$
Use the true $F$ if the row is light. For a heavy row put $F'=\widehat F_i$ as in the reservation argument, and for a light row put $F'=F$. A claim of size $P_a>0$ is equipped with a nonnegative arrival function $t_a(y)$ on the outside points, with mass $l_a=\int t_a$. Suppose
$$
    \sum_a t_a(y)\le1,\qquad
    \int t_a(y) r(y)\ge P_a+\frac{F' l_a^2}{2P_a}.             \tag{1}
$$
Then $\sum P_a\le F$ when $F'=F$. If $F'<F$, require instead that each charged pair is outside the row and is charged in total at most once across all payments. In that case the latter condition gives the conclusion directly by the definition of $F'$.

To prove the first case let $P=\sum P_a$. When $P>F>0$, scale all claims and all arrival functions by $F/P$. The two conditions remain true, so with the scaled quantities and total arrival mass $l$, Cauchy–Schwarz gives
$$
            \int \left(\sum t_a\right) r
              \ge F+\frac F2\sum \frac{l_a^2}{P_a}
              \ge F+\frac{l^2}2 .
$$
Using independent arrivals of probabilities $\sum t_a$ gives the opposite strict inequality from the missing-pair bound, since $l>0$ and the expected missing mass among arrivals is at most $l^2/2-\rho\int(\sum t_a)^2/2$. If $F=0$, adjoining one point at a time gives $r(y)\le0$, so a positive claim is impossible.

## 2. Single points

For a heavy target set $t=\sqrt{F'/2}$. For the score $r=r(y)$ offer the credit
$$
     c(y)=
      \begin{cases}
         0 & r<2t,\\
         (r+\sqrt{r^2-4t^2})/2 & r\ge 2t .
      \end{cases}                                                \tag{2}
$$
A positive credit satisfies $r=c+t^2/c$. On an individual point of mass $\rho$ with credit $c>0$ make a claim $P_a=\rho c$ with arrival probability one at that point and zero elsewhere. This gives (1). The accounting argument only uses up to this much money. When $F'<F$ use the actually charged amount, as required by the reservation rule. In particular, taking more credit than required in a comparison cannot feed the same pair into two different budgets.

Light rows continue to offer the credits in [the light-row argument](pressure.md) with threshold $\sigma$. A positive such credit $c$ obeys $c\ge\sigma$ and $r(y)\ge c+F/(2\sigma)\ge c+F/(2c)$. It also satisfies (1).

## 3. Pairs

Continue the deletion procedure for credits and the single-point priority rule of [the light-row argument](pressure.md). When all remaining internal missing degrees are at most $b_0$, a remaining missing pair $y,z$ can be assigned to a heavy target outside its row whenever
$$
              r(y)+r(z)\ge 2Q+F'/Q,
              \qquad Q=\max(b_0/2,\sqrt{F'/2}).                  \tag{3}
$$
For a pair claim of mass $P_a=\rho^2$ use arrival probability $\rho/(2Q)$ at both points. The mass is $l_a=P_a/Q$, so (1) holds. The sum of these probabilities at a point is at most $b_0/(2Q)\le1$. The pair claims are supported on remaining points, the single claims on previously removed points. Thus (1) applies to their union. For light targets use the earlier pair threshold $n_i(y)+n_i(z)>2\xi_i+2\sigma$ with probabilities $\rho/(2\sigma)$. This works by $2\sigma\ge b_0$ and the light version of (10) there.

If every surviving pair had an eligible target, summing (1) and the reserved-budget cases would give the same contradiction as in Section 4 of joint payments. Hence in the pair case one can prescribe a pair failing the indicated tests at all other rows. This choice allows separate optimization of the thresholds in (2) and (3).

## 4. Changes in the list bounds

For the heavy rows take $s_i=\sqrt{F'_i/B}$, using zero when $B=0$, and set $\tau=\sqrt{B/2}$. As before $\sum s_i^2\le1$. For nonnegative $s$ write
$$
       C(s)=
       \begin{cases}
           b_0+2Bs^2/b_0 & 2\tau s\le b_0,\\
           4\tau s       & 2\tau s\ge b_0 .
       \end{cases}
$$
This is continuous and nondecreasing. Failure of (3) replaces (18) there by
$$
      U(s)=1-2R-C(s)+Bs^2.
$$
Indeed the available list has mass at least $1-\delta_i-2R-C(s_i)$ and $-\delta_i\ge Bs_i^2-M_i/G_0$. The sum bound $L_1$ there continues to hold with $g=\tau$, since (2) implies $r(y)\le 2\tau s_i+c(y)$. Thus the pair sum uses $4\tau\sqrt{m}+2b_0+M/G_0+m_*-B$. The restriction $\tau\ge0.14$ from that parameter choice is unnecessary.

For the debit $T(s)$ in Section 5 of the light-row argument, the same monotonicity holds. Require $b_0(1+1/G_0)\le2$ and $2\tau\le G_0$. In the branch using the varying debit we also have $2\tau(1+1/G_0)\le1$. On the first interval $U(s)+Bs^2/G_0$ is nonincreasing by the bound on $b_0$. On the second it is nonincreasing since $2B(1+1/G_0)\le4\tau$. With constant debit, $U$ itself is nonincreasing under these conditions without the extra test on $\tau$. Thus both the single-list bound and (24) of the light-row argument apply with the new $U$.

In the single-point case let $h'$ be the old upper bound on all heavy credits together, after deducting the guaranteed light credits. Since $r(y)\le2\tau s_i$ when the heavy credit is zero, and otherwise $r(y)=c+B s_i^2/(2c)$ with $\tau s_i\le c\le h'$, each required outside heavy list has mass at least
$$
 z_0=\max\left\{l,\ 1-R-
      \begin{cases}
       2\tau & h'\le\tau,\\
       h'+B/(2h') & h'>\tau .
      \end{cases}\right\}.
$$
The maximum with $l$ again uses optimality of the partition under moving the prescribed point. For $h'\le\tau$, any positive credit gives $r(y)\le 2c\le 2\tau$. For $h'>\tau$, use monotonicity for $c\ge\tau s_i$ and then $s_i\le1$. The sum bound is unchanged with $g=\tau$.

An upper rounding $\bar\tau$ may be used throughout the arithmetic. In the first branch of $C$, keep the displayed formula with the true $B$. If rounding moves a point to the second branch, $4\bar\tau s\ge2b_0\ge C(s)$ at such a point. In the single-point case, replacing the answer by $2\bar\tau$ on a crossed breakpoint is safe since $h'+B/(2h')\le2h'$ there.
