# A cubic upper bound for the cost of a partition

**Research draft, 15 December 2026.** Use the hypotheses of [the deletion lemma](deletion.md) and the estimates in [the stronger deletion proof](sharper.md). In particular, the graph has independence number at most $h$ and every partition into $h$ rows of cost at most $D_h$ has all row masses at least $q>0$.

Put $X=D_h/q^2$. If $0\le X\le 0.165$, the minimum partition cost satisfies
$$
                  \frac{\min M}{q^2}\le \Phi(X),
       \qquad \Phi(X)=0.105X+0.825X^2+11X^3.                 \tag{C1}
$$
For instance, at $X=0.1$ this gives $0.02975$, compared with $0.0355$ from the table in the stronger deletion proof.

## Induction

Rescale all masses as in the earlier notes. For $X\le0.020$, use the certified rates $0.105$ through $0.015$, $0.110$ through $0.018$, and $0.116$ through $0.020$. Each rate is at most $\Phi(X)/X$ over its indicated interval between successive breakpoints. At zero use the minimum-degree argument directly.

Induct on $h$ as before. The case $h=1$ is immediate. A single deletion has cost parameter $P$ and leaves a graph with rescaled parameter at most $X-P$. It satisfies the partition-size hypothesis by appending the deleted set. Thus the mass of crossing edges in its chosen partition is at most
$$
                       e=X-P+\Phi(X-P).
$$
This may replace the earlier $e$ throughout the proof. Its use in (1) of [the stronger deletion proof](sharper.md) remains valid with $p=(1-e)/2$. We want to reinsert the deleted vertices at extra cost at most $\Phi(X)-\Phi(X-P)$. If $P=0$ the deleted set is a clique. Otherwise use boxes with $X_0\le X\le U$, $P_-\le P\le P_+$ and $u\le F/P\le u'$. With $Y_0=(X_0-P_+)_+$ take
$$
 \theta\le0.105+0.825(X_0+Y_0)+11(X_0^2+X_0Y_0+Y_0^2).
$$
In the program take equality rounded down to thousandths. By the difference of cubes, $\theta P\le\Phi(X)-\Phi(X-P)$. Use
$$
 e_+=U-P_-+\Phi(U-P_-),\quad p_0=(1-e_+)/2,\quad F_+=P_+u'.
$$
The upper bound on $b$ from $b^2\le F+e$ now uses $s=\sqrt{e_++P_-u'}$, since $X-P+\Phi(X-P)+P u'$ is nonincreasing in $P$.

## An extra term in the contact bound

In the notation of [the stronger deletion proof](sharper.md), suppose $t>0$. For $y\in L$, the mass of its nonneighbors in $H$ is at most $f_y$ by minimum degree. If it misses $x\in H$, then $f_y\ge 2p-f_x$ by (1) in that proof. Hence
$$
 \int_{\{x\in H:\,xy\notin E\}}
      \max\{1,(2p-f_x)/t\}
 \ \le\ \min(t,f_y)\max\{1,f_y/t\}\le f_y .
$$
Integrating in $y$ gives
$$
 F\ge \int_H m_x\max\{1,(2p-f_x)/t\}.
$$
For $0\le\nu\le\alpha$ and $z=tP_+/(2P)$ we therefore have
$$
 \int_H(\alpha f_x-\nu m_x)
 \le \alpha P-\nu F+\alpha W
       -(\alpha-\nu)\int_H m_x\left(\frac{2p-f_x}{2z}-1\right)_+ .
$$
We used $2z\ge t$. As in that proof, $W$ is the missing mass inside $H$. The desired modification to (6) there is
$$
  y\big[b+\nu m-\alpha f+(1+\alpha)y g(f,m)/2\big]
       -(\alpha-\nu)m(2p-f-y)_+
           \le(\theta-\alpha+\nu u)P_+,\qquad y=2z.           \tag{C2}
$$
Integrate and use the tangent bound (5) there to obtain the required insertion cost at most $\theta P$. With $t=0$ the deleted set is a clique.

## Checking all parameters

Use [curved.py](curved.py) after the two earlier checks. Divide $0.020\le X\le0.165$ into intervals of width $1/400$. In each use $24$ equal intervals for $0\le P\le U$, $20$ for $F/P$ in $[0,1]$, and $150$ for $f$ in $[p_0,2]$ plus the unbounded interval. Subdivision doubles all three counts, repeating only the affected boxes for $P,F/P$. The check on $p_0$ guarantees $1.172P_+<p_0^2$.

The bound $T$ for $z$, the endpoints for $m$ and the first multiplier test are as in [the stronger proof](sharper.md), including the earlier test without the new term when sufficient. When $u'\le0.3$, use the alternative tangent with $a=0.7$ and $r=(2p_0-f)_+/(2p_0)$ in (3) and (5) of that proof. This is valid by the first part of (2) there, applied with $p_0\le p$. Otherwise use its combined tangent with $a=0.55$.

For an interval $l\le f\le v$, in the new term use $d=(2p_0-v)_+$ in place of $2p-f$. The same substitution $m'=\min(m,l)$ works. In fact the coefficient of $m$ outside the tangent is at most $\nu y\le\alpha y$, and $m-m'\le f-l$. The new term is linear in $m'$ for fixed $y$, so the same four endpoints suffice by convexity on each piece. As a function of $y$, (C2) is convex on either side of $d$, and we include $d$ if interior. The program tests witnesses $\alpha,\nu$ on a grid of step $1/4096$, subdividing $[0,T]$ into at most 32 intervals. Only a pair satisfying every inequality for an interval is accepted. This grid restricts the choice of multipliers alone. All graph parameters are covered by closed intervals.

All arithmetic uses integers at scale $9\,600\,000\,000$ with outward rounding. The following commands reproduce the bounds.

~~~text
python -B deletion.py
python -B sharper.py
python -B curved.py
~~~

The last run passed 28,064 boxes including parents, with 6,531 interval checks on accepted boxes and 56 subdivisions. As with the earlier estimates, verification of the arithmetic is separate from verification of the graph arguments.
