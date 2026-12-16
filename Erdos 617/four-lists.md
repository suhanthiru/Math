# Four lists with sparse cuts

Suppose there are four nonempty, disjoint finite lists of vertices of a graph. For each pair of lists let the density of the cut be the fraction of the possible edges that occur. If every such density is at most $19/100$, there is an independent choice of one point from each list.

This estimate follows from [Bondy, Shen, Thomassé and Thomassen, Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf). No optimality of the constant is needed.

Put $c=19/100$. There is a vertex in the first list such that, after its neighbors are removed, the remaining fractions $a,b,d$ of the three other lists satisfy
$$
                    T=a+b+d\ge3-3c.
$$
Indeed, choose uniformly and average. Then $a,b,d\le1$ and $abd\ge T-2\ge0.43$, by the elementary product bound. Each cut in the remaining three lists has density at most $c$ divided by the product of the two corresponding fractions. Thus the nonedge densities have lower bounds $1-c/(ab),1-c/(bd),1-c/(da)$, all positive.

One of the three tests of the quoted triangle theorem, here used on the nonedges, has left side at least
$$
 (1-c/(ab))(1-c/(bd))+1-c/(da)
              =2-\frac{cT-c^2/b}{abd}.
$$
This exceeds one, since $abd\ge T-2>cT-c^2$ by $1-6c+4c^2=0.0044>0$. The other two tests are identical after permuting. This gives an independent choice from the remaining three lists, completing the proof.

## An additional test for unequal cuts

Let $h_{ij}$ count the nonedges between two lists of sizes $s_i,s_j$. If there is no independent transversal then
$$
           h_{12}h_{34}+h_{13}h_{24}+h_{14}h_{23}
                      \le 2s_1s_2s_3s_4 .
$$
Indeed, on any four representatives at most two of the three perfect matchings consist entirely of nonedges, since every possible edge occurs in one of them. Sum over the choices.

In the [finite calculation](finite-proof.md), if a visitor on four supports misses a positive number of members in every one of its private cliques, those four missed lists admit no independent transversal. If the row deficits are $d_i$, the cuts have at most $\min(w,s_i+s_j)+d_i d_j$ edges, so both tests give restrictions using only the sizes. In particular, at $w=19$ with four zero deficits the visitor must miss fewer than ten vertices in at least one row.

