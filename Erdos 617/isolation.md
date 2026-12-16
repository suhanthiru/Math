# Full cliques in colors of small edge count

**Research draft, 15 December 2026.** This supplements [the pivot reduction](peeling.md). The argument counts the edges that would be necessary if a full clique were connected to other vertices. It allows the choice of a sparse color for the residual graph.

Suppose an $r$-coloring on $r^2+1$ vertices has independence number at most $r$ in every color, with $r\ge15$. Remove edges in each color until no single edge can be dropped while maintaining its independence bound. Leave the unused pairs uncolored. Set $B(n)=n(n-1)/2$. By the other colors, each outside vertex has at most one neighbor in a given monochromatic clique of order $r$, counting edges of the clique's color.

Fix one color $G$. Let $q$ be the largest number of disjoint full cliques (order $r$) in this color and put $k=r-q$. The excess $D=e(G)-rB(r)$ satisfies
$$
                  2D\ge (2r-5)k+4r-7                       \tag{1}
$$
by [the full-clique bound](full-lines.md). Here are two alternatives.

* All full cliques are isolated components. Removing them leaves $kr+1$ vertices of independence number $k$, without a full clique.
* There is a full clique that is not isolated. In that case
$$
              2D\ge r(r+1)+(q-2)(q-1)^2-2(r-1).             \tag{2}
$$

In particular **every color with $D\le B(r+1)$** has more than $r/2$ isolated full cliques. Such a color exists by averaging. The assertion about isolation refers to the graph after redundant edges are dropped.

## Proof

An isolated full clique forces every other full clique to be isolated. Indeed outside the first clique the independence number is at most $r-1$. Deleting a second full clique from this remainder leaves independence number at most $r-2$, since one can extend any $r-1$ independent points into the second clique. Thus outside the second clique in the whole graph the independence number is at most $r-1$. An edge from this clique to the outside cannot be critical. Deleting it would have to allow an independent $(r+1)$-set containing both ends and no other member of the clique, impossible. This proves the assertion. In the isolated case independence drops by one per component, and the original independence number is $r$ whenever there is a full clique in another color.

Suppose now that a full clique is not isolated. All full cliques are then nonisolated, and outside each there are $r$ independent points, by criticality of a crossing edge. Take $q$ disjoint full cliques $Q_1,\ldots,Q_q$. The set $R$ outside them has size $kr+1$ and independence number exactly $k+1$. For the lower bound start with $r$ independent points outside $Q_1$ and delete at most $q-1$ of them in the other cliques. For the upper bound, $k+2$ independent points in $R$ would extend greedily through $q-1$ cliques, each time having fewer than $r$ points to avoid, reaching $r+1$.

For any independent $(k+1)$-set $S\subset R$, its points have exactly $k+1$ distinct neighbors in each $Q_i$. Indeed extend through all cliques except $Q_i$ to obtain $r$ independent points. They must cover $Q_i$ and each has at most one neighbor in it. In particular the $q-1$ points in $Q_i$ avoiding $S$ must each have a neighbor in every other $Q_j$, since one could take any such point first when extending and leave $Q_j$ for last. Hence at least $(q-1)B(q)$ edges run between the full cliques.

Fix such an $S$. There are $k(r-1)$ points in $R\setminus S$. Each has at least one neighbor in $S$. If it has exactly one, it belongs to another independent $(k+1)$-set by replacement and therefore has a neighbor in each $Q_i$. So each sends at least two edges to $S\cup\bigcup_i Q_i$. Also $S$ sends $q(k+1)$ edges to the cliques. Inside $R\setminus S$ the complementary Turán bound at independence $k+1$ is at least
$$
      (k+1)B(r)-(r-1)(r+k)=kB(r)-B(r)-k(r-1).
$$
This follows by using $\binom t2\ge B(r)+(t-r)(r-1)$ for the $k+1$ part sizes $t$. Adding these counts gives
$$
       D\ge (q-1)B(q)+q(k+1)+k(r-1)-B(r),
$$
which is (2).

Now (1) implies $q>r/2$ if $D\le B(r+1)$ and $r\ge15$. In this range $(q-2)(q-1)^2>2(r-1)$, contradicting (2) if any full clique is nonisolated. There is at least one other color with a full clique by [the pivot reduction](peeling.md) applied to a full clique in the sparsest color. In particular every color has independence number $r$, as used above.

