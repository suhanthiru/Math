# A random completion of the light pivots

**Research draft, 15 December 2026.** This is a method for handling an unrestricted set of $h$ rows. It turns the independence condition after a change of pivots into an ordinary graph on the remaining vertices. It is related to [Larmer's change of pivots](https://github.com/jacklarmer/erdos-617/blob/main/cutoff8.md) and the [rank and load approach](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-13500/Argument.md). No numerical cutoff is asserted in this note.

Use the [reduced setting](peeling.md) with $k$ independent pivots and independence number at most $k$, and set $\rho=1/r$. Normalize vertex counts by $r$ and edge counts by $r^2$. The $k-h$ pivots to be completed are called light. Each has its own private clique $C_i$ of mass $1-a_i$. Each clique consists of the pivot and all points with just that pivot in their closed neighborhood. Every point of $C_i$ avoids all other pivots. Write $B(t)=t(t-1)/2$, including for real $t$.

Let $Y$ be any set disjoint from all the light cliques, of mass $h+z$. Suppose each point of $Y$ has at most one light neighbor among the pivots. This is automatic if $Y$ consists of points whose supports meet the $h$ other indices. Let $T_i\subset Y$ be the neighbors of the light pivot $i$. For each $y\in T_i$ let $l_i(y)>0$ be the mass of members of $C_i$ nonadjacent to $y$. Use the quantities

$$
 m_i=|T_i|/r,\qquad p_i=\rho\sum_{y\in T_i}1/l_i(y),\quad
 g_i=e(C_i,Y)/r^2,\quad g_{ij}=e(C_i,C_j)/r^2 .
$$

## An auxiliary graph

One can add pairs to the selected color on $Y$ to obtain a graph of independence number at most $h$, with normalized number of added edges at most

$$
 R(p)=\sum p_i g_i+\sum_{i<j}p_i p_j g_{ij}. \tag{1}
$$

For each $y\in T_i$ independently sample one point $q_y$ uniformly from the nonneighbors of $y$ in $C_i$. Add an edge from $y$ to each neighbor in $Y$ of $q_y$. For each $y\in T_i$ and $y'\in T_j$ with $i\ne j$, add $yy'$ if $q_yq_{y'}$ is an edge. The expected costs are at most the first and second terms of (1). A realization of at most that cost exists. For any independent set in the resulting graph, complete it using the original light pivot where $T_i$ is avoided and one sample from an included point in $T_i$ elsewhere. These choices are all independent, proving the bound.

## Using the energy in the other colors

Define
$$
 D=\frac{e(Y)}{r^2}-\frac{1-\rho}{2}h-(1-\rho/2)z .
$$
For any $p_i$ in $[0,1]$, write $P=\sum p_i,\ A=\sum p_i a_i,\ L=h+P,\ s=z-A$. The following bound holds:
$$
 D+R(p)\le
 \rho\left[B(L)+(L-1)s+\sum_i p_i(1-p_i)(1/2-a_i)\right]
 +\frac{s^2-\sum_i(p_i a_i)^2}{2}-(1-\rho)\max(s,0)
 =: K(p). \tag{2}
$$

To see this take $Y$ with a random selection of the $C_i$, including each independently with probability $p_i$. Write $n=(t+u)r$ for the size of their union with $Y$, where $t=h+\#\{\text{selected indices}\}$ and $u=z-\sum_{\text{selected}}a_i$. In each other color the complementary Turán bound is at least $r B(t)+r(t-1)u+r\max(u,0)$, from the two linear bounds of slopes $t-1,t$. After subtracting these floors from $B(n)$, the normalized edge count in the selected color is at most
$$
 \frac{1-\rho}{2}t+(1-\rho/2)u+
 \rho B(t)+\rho(t-1)u+\frac{u^2}2-(1-\rho)\max(u,0).
$$
The clique $C_i$ contributes $(1-\rho)/2-(1-\rho/2)a_i+a_i^2/2$. Subtract the clique terms and take expectations, using independence to evaluate the variance terms and $\mathbb E\max(u,0)\ge\max(s,0)$. This gives (2).

In particular if the coefficients from (1) are at most one, then $K(p)\ge z^2/(2h)$ by quadratic Turán in the auxiliary graph for $h>0$. There is a partition of $Y$ into $h$ parts with masses $1+\delta_j$ and normalized total number $M$ of missing pairs within those parts in the **original** graph satisfying
$$
 M+\tfrac12\sum_j\delta_j^2\le D+2R(p)\le K(2p)
 \quad\text{if }p_i\le1/2. \tag{3}
$$
For the first step, partition the auxiliary graph by successive minimum-degree closed neighborhoods, adding empty parts to make $h$ parts. At every deletion the edges out of the part are at least twice its internal missing pairs by minimum degree. Thus the auxiliary missing pairs plus half the squared deviations are bounded by $D+R(p)$. Removing the added edges costs at most $R(p)$ again. The last step uses $2R(p)\le R(2p)$. The first inequality of (3) holds without $p_i\le1/2$.

## Testing one or two prescribed vertices

For any partition as above let $F$ be the normalized number of edges of the original graph crossing the parts of $Y$. Then $F=D+M-\tfrac12\sum\delta_j^2$.

Suppose some independent set $X$ of one or two prescribed points can be extended to more than $k$ points by adding one representative from each of a specified set of parts of $Y$ and completing all the light pivots except for specified exemptions. Here this means that the requested number of additional choices suffices numerically. In each required part use the list of points outside the closed neighborhood of $X$. Let $b^2>0$ be a lower bound on the product of the masses of any two of these lists, and $d>0$ a lower bound on each list mass, with $d\le b$.

For every required light pivot already affected by $X$, let $u_i>0$ lower-bound the mass of its clique avoiding $X$ and put $q_i=b^2/(d u_i)$. For every other required light pivot let $u_i(y)>0$ lower-bound the mass of its clique avoiding $X$ and $y$ for each $y\in T_i$ in the lists. Put $q_i=\rho\sum_y 1/u_i(y)$ over these $y$. Set $q_i=0$ on exempt pivots. Then
$$
 b^2\le F+R(q) . \tag{4}
$$
In particular, when all $q_i\le1$,
$$
 b^2\le M-\tfrac12\sum_j\delta_j^2+K(q).
$$

Indeed, sample uniformly and independently from all required parts and the cliques affected by $X$, using their restricted lists. For each selected point $y$ affecting a further required light pivot, sample the corresponding $q_y$ as in the first argument but now avoiding $X$ too. Check the expected number of conflicts. Between two distinct parts each ordered choice of prescribed representatives has probability at most $\rho^2/b^2$. For one affected light row and a part the bound is $\rho^2/(d u_i)$, and between two affected light rows it is $\rho^2/(u_i u_j)\le\rho^2 q_i q_j/b^2$. For any newly sampled representative, conflicts with its own triggering point or with $X$ are impossible. For conflicts with another part or another newly sampled representative use the two distinct parts bound on the triggering and other points, and sum over triggers as in (1). For its conflicts with already affected light rows use the one-part bound. All expectations sum to at most $(F+R(q))/b^2$. If this is below one, the choices can be made independent, keeping the unused required light pivots. This would contradict the independence bound.

## Fractional assignments and lost mass

For (1) we need only an assignment of probability distributions to the triggers $y\in T_i$. The distribution for $y$ must be supported on its allowed members of $C_i$, and the sum of the probabilities received by any one member of $C_i$ must be at most $p_i$. The same assertion holds in (4) with $q_i$ at the newly affected rows, using the lists that avoid $X$. This follows by summing the edge probabilities over possible triggers in the same proof. Equation (2) holds for any such coefficients between zero and one.

For the test (4) we can even reduce the weights on individual triggering points $y$ from one to $\beta_y\in[0,1]$. Use normalized list masses after this reduction in $d,b$. Choose the point in each part with probability proportional to its weight. Assign only $\beta_y$ units of probability mass from $y$ to allowed members, and condition on the choice of $y$ by dividing this assignment by $\beta_y$ when positive. The factors cancel. Each lost unit of normalized mass is subtracted from just one part, so on any two different lists the **combined** loss is bounded by the total mass lost. Triggers in the parts not sampled may be ignored. Triggers for light indices that are exempt or already handled do not require any weight reduction.

For a fixed ordinary light row let $t$ be the mass of any subset of the triggers and $l$ the mass of the union of their allowed lists. A necessary and sufficient condition to lose at most mass $\eta$ with per-member load at most $p$ is
$$
                     t\le p l+\eta
$$
for every subset. Indeed, send one unit to each trigger from a source, use unbounded arcs to its allowed members, and arcs of capacity $p$ from each member to a sink. A finite cut with the given subset on the source side costs at least the number of excluded triggers plus $rpl$, with equality possible. Apply the max-flow min-cut theorem. For (1) use $\eta=0$.

### A bound on all subsets at once

Suppose $B_i=C_i\cup X_i$ with $x_i=\mu(X_i)$, where $\mu$ denotes normalized vertex mass and every point of $X_i$ misses at most $V$ of $C_i$. Take triggers outside $B_i$ missing at least $V$ each. For a nonempty subset use $l$ first for the union mass **before** excluding the neighbors of prescribed points. Thus $l\ge V$. Apply the missing-pair bound to $B_i$ together with this subset. Missing pairs in it have mass at most
$$
       x_i V+t l+(x_i+t)(x_i+t-\rho)/2 .
$$
It follows that
$$
 t(1-l-x_i-t/2-\rho/2)\le H_i,\qquad
 H_i=(1-\rho)a_i-x_i(1-V-x_i/2-\rho/2)\ge0 . \tag{5}
$$
The last inequality uses just $B_i$. If all triggers together have mass at most $m_i$, put $J_i=1-x_i-m_i/2-\rho/2$. When the prescribed vertices exclude mass at most $v$ of $C_i$, it suffices to check
$$
  t\le p\max(0,l-v)+\eta\qquad
  (l\ge V,\ 0\le t\le m_i,\ t(J_i-l)\le H_i).
$$
For positive $m_i$, the largest feasible $t$ is $H_i/(J_i-l)$ until $l=J_i-H_i/m_i$, then $m_i$. In the zero-$H_i$ case there may be a jump at $J_i$, at which the value is $m_i$. By convexity on the first interval and monotonicity of the right side, it suffices to check $V$, $v$ if at least $V$, and $J_i-H_i/m_i$ if at least $V$. This sufficient test can include values of $l$ larger than the actual clique. In the unprescribed case with $0<V<J_i$, one convenient upper bound on the required load is
$$
 \min\left(\frac{m_i}{V},\ \frac{H_i/V+m_i}{J_i}\right).
$$
Indeed $t J_i\le H_i+tl$, and one can divide by $l$. Using the endpoint test can improve on this simple bound.


