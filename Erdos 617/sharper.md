# A stronger bound for the cost of a partition

**Research draft, 15 December 2026.** This strengthens the constant in [the deletion lemma](deletion.md) by controlling missing pairs among the vertices that may change rows. Use the statement, induction, notation and rescaling in that note. In particular pair masses below have already been divided by $q^2$, vertex masses by $q$. The version here is valid for each of the 37 additional pairs $(U,\theta)$ given in [sharper.py](sharper.py). For instance $(0.100,0.355)$ works. The calculation checks only the estimates, so the graph proof needs separate review.

## Contacts of independent sets

We are at the single deletion in the earlier proof. For clarity, $S$ is a minimum-degree closed neighborhood and $h-1$ rows of mass at least one are already available outside $S$. Their crossing edge mass is at most $e=(1+\theta)(U-P)$. Write $f_x$ for the mass of neighbors of $x\in S$ outside $S$. Put $p=(1-e)/2$. The low vertices $L$ have $f_x<p$ and form a clique. The other vertices of $S$ form $H$, of mass $t$. Use $W$ for the missing-pair mass inside $H$, and $F=\int_L f_y$. For $x\in H$, let $m_x$ count by mass its nonneighbors in $L$, and $b_x$ be the least mass of nonneighbors in any of $L$ and the other rows. Integrals here are sums weighted by vertex mass.

For any independent $I\subseteq S$ of size $d\ge2$,
$$
                  \sum_{x\in I} f_x \ge d-1-e\ge (d-1)2p.       \tag{1}
$$
Choose one uniform point in each other row, independently. The expected number of choices adjacent to $I$ plus the expected number of edges between choices is at most $\sum_{x\in I}f_x+e$. Deleting the former choices and at most one point per such edge gives an independent set with $I$. At least $d-1$ deletions are necessary, proving (1).

For an independent set $I\subseteq H$, apply (1) to those members with $f_x<2p$. For a singleton use $f_x\ge0$. This gives the first of
$$
    \sum_{x\in I}(2p-f_x)_+\le 2p,\qquad
    \sum_{x\in I}m_x(2p-f_x)_+\le F .                          \tag{2}
$$
For the second, for each $y\in L$ take the members of $I$ with $f_x<2p$ nonadjacent to $y$, and adjoin $y$. By (1) the sum of $2p-f_x$ over these members is at most $f_y$. Integrate over $L$.

### From (2) to missing pairs

If $r_x\ge0$ and $\sum_{x\in I}r_x\le1$ on every independent set of $H$, then
$$
                     2W\le t^2-\left(\int_H\sqrt{r_x}\right)^2.    \tag{3}
$$
Indeed give the vertices arbitrary nonnegative weights of sum $t$. Add twice the weighted missing-pair count to the square of the weighted sum of $\sqrt{r_x}$. If two adjacent vertices have positive weights, this expression is convex along the segment redistributing their combined weight. Take an endpoint without decreasing the expression. After finitely many steps the support is independent. There the missing-pair term is $t^2$ less the sum of the squared weights and the square term is at most that sum by Cauchy–Schwarz. This proves (3) on taking the original weights equal to vertex mass.

First take $r_x=(2p-f_x)_+/(2p)$, which is at most $1/2$. With $F_H=\int_H f_x$, for $t>0$ put $y=F_H/(2pt)$. Since $\sqrt{r_x}\ge\sqrt 2\,r_x$, (3) gives
$$
        2W\le t^2(1-2(1-y)_+^2)\le 1.172\, t^2 y .
$$
The last inequality holds for $y\ge1/2$, since $4-2\sqrt2<1.172$. In particular, writing $c=1.172$,
$$
             W\le ct F_H/(4p),\qquad p t-ct^2/4\le P.           \tag{4}
$$
For the second inequality use $F_H\le P+W,\ pt\le F_H\le2P$ from the earlier lemma and $cP<p^2$. This last condition is checked in the certificate.

For a different use of (3), suppose $P>0$ and use bounds $e\le e_+$, $p_0=(1-e_+)/2$, $F\le F_+$ with $F_+>0$. By (2) we may take
$$
 r(f,m)=\frac{(2p_0-f)_+}{2}\left(\frac1{2p_0}+\frac m{F_+}\right).
$$
In fact both summands before averaging satisfy the independent-set condition since $p_0\le p$. Take $a=11/20$. A tangent bound for the negative square in (3) gives
$$
             W\le\frac t2\int_H g(f_x,m_x),\qquad
             g(f,m)=1+a^2-2a\sqrt{r(f,m)}.                    \tag{5}
$$
On the true data $0\le r\le1$ and $g$ is nonnegative.

## The inequalities checked

The earlier lemma gives $F\le P$, and for any $0\le\nu\le\alpha$,
$$
             \int_H(\alpha f_x-\nu m_x)\le \alpha P-\nu F+\alpha W .
$$
Inserting all vertices of $H$ in their preferred rows costs at most $\int_H b_x+W$. We want this at most $\theta P$. The case $P=0$ already follows from the earlier proof. Use bounds $P\in[P_-,P_+]$, $F/P\in[u,u']$. Let
$$
                           z=\frac{tP_+}{2P}.
$$
For a given interval containing $z$, it suffices to have common $\alpha,\nu$, with $0\le\nu\le\alpha$, such that throughout the interval and for every vertex of $H$,
$$
 2z\{ b_x+\nu m_x-\alpha f_x+(1+\alpha)z g(f_x,m_x)\}
                  \le (\theta-\alpha+\nu u)P_+.              \tag{6}
$$
Indeed $z\ge t/2$. Integrate (6), use (5) and the displayed integral inequality, and divide by $2z$ when $t>0$. This gives $\int_H b_x+W\le\theta P$. The zero-mass case is immediate.

### Bounding $z$

Use the same $24\times20$ boxes for $P,F/P$ as in the earlier proof. Thus $F_+=P_+u'$, $e_+=(1+\theta)(U-P_-)$. By (4),
$$
                 z\le T=\frac{P_+}{p_0+\sqrt{p_0^2-cP_+}} .
$$
In fact $z\le P_+/p_0$ by $pt\le 2P$, and the larger root of $2p_0 z-c z^2=P_+$ exceeds $P_+/p_0$ when $cP_+<p_0^2$. The quadratic inequality follows on multiplying (4) by $P_+/P$.

Also $f_x-m_x/2\ge d=p_0-F_+/(2p_0)$ by the proof in [deletion.md](deletion.md). With $W\le t^2/2$ this gives $2dz\le P_+(1-u/2)+2z^2$. When $d>0$, the roots are real and $T$ is strictly below the larger one, use the smaller as an additional upper bound.

### Testing vertices

Divide $[p_0,2]$ into 100 equal intervals and include $[2,\infty)$. For an interval $[l,v]$, use the upper bounds $M_0,A,s,b_*$ of [the earlier calculation](deletion.md), so
$$
  m\le M_0,\quad b\le \min(m,b_*),\quad m(b-A)\le F_+.
$$
For the unbounded interval one may take $A=s$ and restrict $m$ to $l$ after the truncation below. Replace $f$ by $l$ in the linear part, $v$ in $g$, and replace $m$ by $m'=\min(m,l)$ in both. These are upper estimates because $\nu\le\alpha,\ m\le f$, and $g$ is nondecreasing in $f$ and nonincreasing in $m$.

Put $w=\min(l,M_0)$, and $w_0=w$ when $b_*\le A$, otherwise $w_0=\min(w,F_+/(b_*-A))$. Round $w_0$ upwards, still capped at $w$. For $b,m'$ use the following four pairs.
$$
 (0,0),\quad(b_*,\min(w,b_*)),\quad(b_*,w_0),\quad
             (\min(b_*,A+F_+/w),w).
$$
When $w=0$ take $b_*$ in the last expression. For $m'\le \min(w,b_*)$ we may use $b\le m'$ except at $m'=l$, where the displayed endpoint itself allows $b_*>l$. On $[b_*,w_0]$, if nonempty, use $b\le b_*$. On $[w_0,w]$ if $w_0<w$, use $b\le A+F_+/m'$. At the upward-rounded $w_0$ the reciprocal bound is at most $b_*$. If rounding gives $w_0<b_*$, the first and last intervals simply overlap when $w_0<w$. These intervals cover $[0,w]$. Each resulting expression on the left of (6) is convex on its interval of $m'$, since the negative square root is convex. This justifies the endpoints.

For fixed multipliers (6) is convex in $z$, so it suffices to check both ends of each interval. A first check takes $\alpha=\theta/(1-\lambda u),\ \nu=\lambda\alpha$, testing
$$
             (b+Tg)(1-\lambda u)\le\theta(l-\lambda m'-Tg)
$$
for a common $\lambda\in[0,1]$ in millionths. Otherwise bisect $[0,T]$ up to three times. On each interval try $\alpha=i/(25-i)$ for $0\le i\le24$ and intersect the linear inequalities in $(25-i)\nu$ on a grid of millionths. The discretization restricts only the choice of witnesses. Graph parameters range over full intervals.

Run `python -B sharper.py` in the project directory. The integer program uses outward bounds and also imports the table from `deletion.py` for use by the combined certificate. Its 37 new bounds use 17,760 boxes. Of these, 1,424 use the interval check.
