# A quadratic local bound for Erdős 617

**Research draft, 15 December 2026.** Call the coloring balanced if every color graph has independence number at most $r$. All graphs here are finite and simple. Write $B(t)=\binom t2$ and $w=r-1$.

**Proposition.** Suppose the coloring is balanced and $r\ge6k^2$. In any one color, every $kr$-vertex set with independence number at most $k$ partitions into $k$ cliques of order $r$. Consequently every $kr+1$ vertices contain an independent set of size $k+1$ in that color.

This is a partial result. The desired conclusion for the problem is at $k=r$, well beyond the hypothesis. The [earlier growing-range argument](https://erdosproblems.ai/wiki/research/erdos_617/independent/growing_local_independence_range) motivated this formulation. The proof uses ideas from [Larmer's labels](https://github.com/jacklarmer/erdos-617/blob/main/eight.md), the [arrival-count argument](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-13500/Argument.md), and [the packing lemma](packing.md). No claim of priority is intended.

## Finding a family of private cliques

Write $G$ for the selected color, $W(S)$ for the number of missing pairs in $S$. In each other color deleting one endpoint of each edge leaves at most $r$ vertices, so

$$ W(S)\ge w(|S|-r). \tag{1} $$

In particular there is no $(r+1)$-clique, and each outside vertex has at most one neighbor in an $r$-clique. When the independence number is at most $k<r$, removing an $r$-clique lowers the independence bound by one, since otherwise $k$ independent points outside could be extended into the clique. Thus it suffices to exclude, for each $j\le k$, a set of $jr$ vertices of independence at most $j$ and without an $r$-clique. This gives the partition by successive removal. For $kr+1$ vertices remove one vertex first and obtain such a partition on the others. Removing those $k$ cliques from the full set would leave a vertex with independence bound zero.

Suppose $j$ is the first failure and let $H$ be the induced graph on such $jr$ vertices. We have $j\ge3$. The case $j=1$ is immediate. For $j=2$ the complement on the set is triangle-free with maximum degree at most $r-1$, and has at least $r(r-1)$ edges by Turán's theorem in the other colors. Hence it is regular of degree $r-1$. It cannot be bipartite, since that would give an $r$-clique in $H$. A shortest odd cycle has length $b\ge5$ and is chordless. Each outside point has at most two neighbors in it, since among at least three cyclic gaps, all of length at least two, an odd one would give a shorter odd cycle. Thus $b(r-1)\le 4r$, impossible for $r\ge6$.

Every vertex of $H$ has degree at least $r$, by applying minimality to the complement of its closed neighborhood. Also $\alpha(H)=j$. Turán's theorem in the $w$ other colors gives

$$ 2e(H)\le jr(r-1)+rj(j-1). $$

There are at least $q=r-j+2$ disjoint independent $j$-sets in $H$. Indeed let $e_0$ be the smallest number of edges on these vertices in any other color. Averaging and the minimum degree give

$$ 2e_0\le \frac{jr(jr-1)-jr^2}{r-1}=rj(j-1)+\frac{rj(j-2)}{r-1}. $$

For $j\ge4$ apply the [packing lemma](packing.md) with $g=j-1$ in this color, whose clique number is at most $j$ and independence number at most $r$. Its disjoint $j$-cliques number at least $r-r(j-2)/(r-1)>r-j+1$. For $j=3$ we have $e_0<3r+2$, so [Brouwer's refinement of Turán](https://ir.cwi.nl/pub/6791/6791D.pdf) in complementary form gives a partition into $r$ cliques, necessarily all triples.

Put $t_v=d_H(v)+1-r\ge1$. Choose $j$ independent pivots with sum of $t_v$ at most $rj(j-1)/q$ by averaging over these disjoint sets. For each pivot $i$ let $C_i$ consist of the vertices whose closed neighborhood contains just that pivot among the $j$ pivots. This is a clique, since two nonadjacent vertices in it could replace the pivot. Write $|C_i|=r-b_i$, where $b_i\ge1$. Call the remaining $m=\sum b_i$ vertices visitors. Each sees at least two pivots, so counting incidences of closed neighborhoods gives

$$ m\le\sum_{\text{pivots}}t_v\le rj(j-1)/q. $$

## Estimating missed lists

Use the following exact rational constants with $x=1/j$.

$$ b=\tfrac16-\tfrac5{36}x,\quad s=0.312-0.16x,\quad
   \tau=(1-s)/2,\quad p_0=0.149-0.12x,\quad
   u=\frac{x(1-x)/6+b^2/4}{\tau-b}. $$

We will use

$$
 m/r\le b,\quad (1-x)/12+b^2/2\le s^2,\quad
 2s^2/(1+s)\le p_0,\quad b/2\le p_0,\quad
 b+u/2+p_0<\tau. \tag{2}
$$

The first follows from $j(j-1)/q\le (1-x)/(6-x)\le b$. For the second the difference has positive coefficients as a quadratic in $x$. For the third, $p_0(1+s)-2s^2=0.0008+0.0184x-0.032x^2>0$ on $[0,1/3]$. The fourth is immediate there. For the last, $\tau>b$ and

$$ 2(\tau-b)(\tau-b-p_0)-x(1-x)/6-b^2/4
  =1397/450000-(3037/135000)x+(201011/648000)x^2>0 $$

by the negative discriminant.

By (1), there are at most $w+(b_i-1)(b_h-1)$ edges between distinct $C_i,C_h$. In total there are at most

$$ rB(j)+m^2/2\le s^2r^2 $$

such edges. At most $(j-1)r+m^2/4\le (\tau-b)ur^2$ of them are incident to any one $C_i$.

Here is the transversal test. For a list in each of some private cliques, if the product of the two smallest list sizes exceeds $s^2r^2$, independent representatives exist. Indeed choose each representative uniformly and independently. The expected number of edges between them is less than one. For just one list it suffices that it be nonempty.

Assign every visitor to a clique in which it misses the fewest vertices, breaking ties arbitrarily. If it misses $p$ there, then $p\le sr$, since representatives in its missed lists across all cliques would give $j+1$ independent points with it. Moreover if $p>0$, its second smallest miss count is at most $s^2r^2/p$.

Let $B_i$ be $C_i$ with its $c_i$ assigned visitors included. For $y\in B_i$ define

$$ A(y)=\max_{h\ne i}\big(b_h+|N_H(y)\cap C_h|\big). $$

Mark $y$ if $A(y)\ge\tau r$ and send it as an arrival to one maximizing $h$. This adds a copy to the count for $h$ while retaining $y$ in $B_i$. If a pair $y,z$ in $B_i$ is nonadjacent, some other $C_h$ has at most $sr$ points avoiding both, by the same transversal test now with $j-1$ cliques. Thus $A(y)+A(z)\ge (1-s)r$, and at least one endpoint is marked.

For a marked visitor missing $p$ members of its assigned clique,

$$ A(y)-p\ge (\tau-p_0)r. \tag{3} $$

This follows from the marking threshold for $p\le p_0r$. Otherwise $A(y)\ge r-s^2r^2/p$ by the second smallest miss count. On $p_0\le z\le s$, the function $1-s^2/z-z$ is increasing and at $z=p_0$ is at least $\tau-p_0$ by (2).

## Balancing the counts

Write $a_i$ for the number of marked visitors in $B_i$, $z_h$ for the number of arrivals at $h$. Among those arrivals, at most $ur$ are original members of other private cliques, since each has at least $(\tau-b)r$ edges to $C_h$ and we have the incident-edge bound above. For $i\ne h$,

$$ z_h\le ur+a_i+m-c_i-c_h. \tag{4} $$

Indeed only marked visitors can arrive, with at most $a_i$ from $B_i$, none from $B_h$, and at most $m-c_i-c_h$ from elsewhere.

Every missing pair inside $B_i$ has a marked endpoint. Charge each marked member of $C_i$ at most $c_i$. Charge each marked visitor $y$ at most $p+c_i-(a_i+1)/2$, where $p$ counts its missed members of $C_i$. This covers all missing pairs, by counting pairs of marked visitors in halves, and allowing every pair of a marked visitor with an unmarked visitor.

On the other hand apply (1) to $B_h$ with all its arrivals added. A new arrival $y$ accounts for at most $r-A(y)+c_h+(z_h-1)/2$ additional missing pairs, again counting pairs of arrivals in halves. Thus

$$ W(B_h)\ge w(c_h-b_h)+
 \sum_{y\text{ arriving at }h}\big(A(y)-c_h-(z_h+1)/2\big). $$

Sum over $h$. The first terms sum to zero. Every marked point contributes strictly more in this lower bound than its charge above. For a visitor from $B_i$, subtracting its charge leaves at least

$$ (\tau-p_0)r-c_i-c_h-(z_h-a_i)/2
 \ge (\tau-p_0-b-u/2)r>0 $$

by (3), (4) and $c_i+c_h\le m$. For an original clique member from $B_i$, the difference is at least $\tau r-c_i-c_h-(z_h+1)/2$. This time one of the at most $ur$ original members arriving at $h$ is the point itself. Using $z_h\le ur+m-c_h$ and $c_i+c_h\le m$ gives a lower bound $(\tau-3b/2-u/2)r-1/2$.

At $0\le x\le1/3$ we have $p_0-b/2>0.048$ and $r\ge54$, so this too is strictly positive by (2). Consequently no marked point exists. Then every $B_i$ is a clique, impossible since $jr$ vertices in $j$ cliques force one of order at least $r$. This proves the proposition.
