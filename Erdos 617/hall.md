# Replacing pivots under a bound on the use of each representative

**Research draft, 16 December 2026.** The [finite argument](finite-proof.md) uses an independence bound $k$ in one color on $kr+x$ points. Write $w=r-1$, $W_*$ for a lower bound on missing pairs on any $r$ points, and $B(j)=\binom j2$. In the following test assume $w\ge19$ and $W_*\ge6$. Use $W(U)$ for the number of missing pairs inside $U$, so
$$
 W(U)\ge w T(|U|,r)\ge w(|U|-r)
$$
with $T$ the minimum edge count for the indicated order and independence bound. This argument builds on the [earlier random replacement argument](replacement.md). Here some of the replaced pivots can have private cliques of size $r-2$.

## Removing some triggers

Choose $l<k$ private cliques $C_i$ with sizes $w-b_i$, $b_i\in\{0,1\}$. A light clique has $b_i=0$. For a vertex outside the chosen cliques that sees a chosen pivot, call it a trigger at that pivot, with list consisting of the points of $C_i$ it misses. The original number of triggers there is $f_i=1+b_i+a+v_i$. For the $j$ shortest lists, the largest length is at least
$$
 Q_i(j)=\max\left(0,\left\lceil
 \frac{\max(W_*{\bf1}_{j>b_i},w(j-b_i-1))-B(j)}j\right\rceil\right).       \tag{1}
$$
Indeed use $W$ on these $j$ triggers together with the clique. The same estimate holds for any $j$ lists.

At each chosen clique discard the $b_i$ triggers with shortest lists, or all triggers there if fewer. Choose all these sets before making the discards. Each remaining list has at least six elements at a light clique and at least three elsewhere. A remaining double cannot trigger two chosen pivots. For a double with those two list lengths $p,q$, we would have $(p-1)(q-1)\le 1+b_i b_j\le2$ as in the finite proof.

Write $H$ for the total support surplus, which counts a visitor of support size $s$ with weight $s-2$. Make further discards as follows.

* With at most one chosen clique of size $w-1$, discard all remaining triggers at three or more chosen pivots. If all chosen cliques are light, each costs at least two units of $H$. Indeed a triple on three light pivots is impossible by the three-list test, since all three lists have size at least six and the cuts are bounded by the sums of the corresponding lengths. Otherwise charge one unit.
* With two or more chosen cliques of size $w-1$, discard all remaining triggers at two or more chosen pivots, charging one unit each.

Let $s$ be the number of further discarded vertices and $\nu$ the cost in units per discard. Thus $s\nu\le H$. If too few pivots were chosen to make these discards, take $s=0$. On removing the chosen cliques and all discards the remaining set $Y$ has order at least
$$
                      hr+z,\qquad h=k-l,\quad z=x+l-s .
$$
Indeed at most $\sum b_i$ vertices were discarded initially. It suffices to retain any $hr+z$ points of $Y$ when $z>0$.

## Two simultaneous choices

A vertex triggering two chosen pivots needs an independent pair of representatives from its two lists $A,B$, of lengths $a',b'$ respectively. Here $B$ is in a light clique $C$. For every completely joined $X\subseteq A,\ Y'\subseteq B$ of sizes $u,v$,
$$
                          uv\le b'+u.                                      \tag{2}
$$
Apply $W$ to $C$ together with the trigger and $X$. At most $b'$ pairs are missing between the trigger and $C$, at most $u$ between the trigger and $X$, and at most $wu-uv$ between the cliques. The lower bound is $wu$.

There is a probability distribution on independent choices in which the probabilities at individual points are at most $1/P$ and $1/Q$ respectively if
$$
                  (a'-u)/P+(b'-v)/Q\ge1                                    \tag{3}
$$
for all these completely joined pairs of subsets. This is the flow criterion on the bipartite graph of allowed pairs, with capacities $1/P$ into each first-list point, $1/Q$ out of each second-list point and unit capacity on each allowed edge. A cut of capacity below one cannot cut any allowed edge and therefore gives the forbidden subsets.

If both cliques are light take $P=a'-1,\ Q=b'-1$. When $u$ or $v$ is at most one, (3) follows immediately. Otherwise we need
$$
            (u-1)/(a'-1)+(v-1)/(b'-1)\le1 .
$$
By (2) and its reverse we have $b'\ge u(v-1)$ and $a'\ge v(u-1)$. For $u,v\ge3$ each ratio is at most $2/5$. If $u=2$ the first is at most $1/5$ and the second is at most $2/3$ when $v\ge3$, at most $1/5$ for $v=2$. The other order follows by symmetry.

If $A$ is in a clique of size $w-1$, take $P=a'-1,\ Q=b'-1-\lfloor b'/3\rfloor$. For $u\ge3$ we have $v\le1+\lfloor b'/3\rfloor$, proving (3). For $u=2$ the first summand is at least $1/2$ and the second at least $(b'/2-1)/Q\ge1/2$. The case $u\le1$ is immediate. Thus when one chosen clique is smaller, the same weaker denominator for all light lists works, whether or not the smaller clique occurs in the particular pair.

## The load at a chosen clique

The load at a point is the sum of its marginal probabilities over all triggers there. Use the two-list distributions first, independently for different triggers. At a fixed clique write $b=b_i$, $f=f_i$ and $R(q)$ for its denominator just proved for a list of length $q$. This is nondecreasing. Let $m$ be the number of remaining triggers at this clique that require two lists. If allowed at all, $m\le\min((f-b)_+,H-\nu s)$. The maximum load so far is at most
$$
                        \sum_{a=1}^m 1/R(Q_i(b+a)) .
$$
Indeed this follows by ordering the $m$ lists by length and using the initial discards and (1).

Consider $j$ of the remaining single-list triggers with union size $u$. Thus $1\le j\le f-b-m$, $Q_i(b+j)\le u\le w-b$. Together with the $b$ initially discarded lists here, these have total length at most $(b+j)u$. In the ordered two-list family, its $a$th list therefore has length at least
$$
 D_a=\max\left(Q_i(b+a),\left\lceil
 \frac{\max(W_*,w(t-b-1))-B(t)-(b+j)u}{a}\right\rceil\right),
 \qquad t=b+j+a .
$$
Hence these $m$ triggers use load within that union at most $\sum_{a=1}^m\min(1,u/R(D_a))$.

Take $p$ at least the maximum load bound so far and at least
$$
                 \frac{j+\sum_{a=1}^m\min(1,u/R(D_a))}{u}                 \tag{4}
$$
for every allowed $m,j,u$ at every selected clique. Then all single-list triggers have distributions with all final loads at most $p$. Indeed subtracting the two-list loads from $p$ pointwise leaves enough capacity in the union of any $j$ single lists, by (4). Use the same flow theorem on the graph between the single-list triggers and their lists. The arithmetic test uses upper rounding in units of $1/10000$ and can skip a case if a denominator is nonpositive or $p>2$.

## Repairing the remaining graph

For $p\le2$ the [random completion argument](replacement.md) produces a graph on $hr+z$ points with independence at most $h$ by adding at most
$$
          A=\sum_i f_i(f_i-b_i)_+ - s\sum_{\text{smallest }t}f_i
               +p\,E'_{\rm sel}                                             \tag{5}
$$
edges. Here the first sum and the smallest counts refer to selected indices, $t$ is three or two according to the threshold for further discards, and $E'_{\rm sel}$ is the sum of above-baseline excesses on the selected cliques. Each of their members has $f_i$ neighbors outside its own clique plus its above-baseline excess. At most $(f_i-b_i)_+$ triggers remain there after the first discards. Each further discard saves the baseline cost at at least $t$ indices. For $s=0$ the saving is zero. In a trace one can subtract from the total remaining budget the direct row costs for all unselected rows, which use none of the excesses counted in $E'_{\rm sel}$.

To bound the necessary number $a$ of additions from below, write $n=hr+z,\ U=B(n)-wT(n,r)$. Require $a\ge T(n,h)-U$. If the repaired graph is partitionable into $h$ cliques, $a\ge wz$ by the original missing-pair bound inside the cliques. Otherwise for $h\ge2$ use Brouwer's bound $a\ge T(n,h)+\lfloor n/h\rfloor-1-U$ as in the earlier argument.

Here are further necessary tests for integers $0\le a<wz$. Put
$$
               D=U+a-hB(r)-(r-1/2)z,\qquad g=wz-a.
$$
Every partition into $h$ parts in the repaired graph has at least $g$ missing internal pairs. Deleting minimum closed neighborhoods gives such a partition with at most $D$ missing pairs, by the argument in [the robust estimate](robust.md). Thus $D\ge g$. These tests alone are called the simple version.

In the strengthened version, if $r\ge24$, also require $D>0.064r^2$ by [the half-cost lemma](half.md). In any partition into $h$ parts of cost at most $D$, letting $s_i$ denote their actual orders, we have
$$
 w\left(z+\sum_i(r-s_i)_+\right)=w\sum_i(s_i-r)_+\le D+a .
$$
Thus each part has size at least $q=r-\lfloor(D-g)/w\rfloor$. If $q>0$ and $D/q^2\le0.165$, then the [cubic estimate](curved.md) gives the further necessary inequality
$$
       g\le q^2\Phi(D/q^2),\qquad \Phi(x)=0.105x+0.825x^2+11x^3 .
$$
The actual edge count may be smaller than $U+a$. Both the upper bound on the partition cost and the argument using $q$ remain valid by monotonicity. A strict failure for every possible addition count through (5) excludes the trace.

