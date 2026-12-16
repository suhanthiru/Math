# A packing estimate close to the minimum edge count

**Research draft, 15 December 2026.** This is an extra test in the [finite argument](finite-proof.md). It applies when the other color with the fewest edges has a small loss from the balanced Turán example. The parameters $k,t$ below are the clique size and independence bound in that other color. In the application $t=r$.

Write $B(k)=\binom k2$. Let $k\ge6$, and let $H$ have clique number at most $k$ and independence number at most $t$.

1. On $kt+1$ vertices, if $e(H)\le tB(k)+k+(k-1)$, there are $t$ disjoint $k$-cliques.
2. On $kt$ vertices, if $e(H)\le tB(k)+k$, there are at least $t-1$ disjoint $k$-cliques.

We use [Brouwer's theorem](https://ir.cwi.nl/pub/6791/6791D.pdf) in complementary form. On $kt+c$ vertices, $c\ge1,\ t\ge2$, a cover by $t$ cliques is impossible and we have
$$
               e(H)\ge tB(k)+kc+k-1.
$$
This uses only the tangent of the Turán floor and the first $k-1$ extra edges.

For a minimum-degree vertex let $S$ be its closed neighborhood of size $s$, let $D$ count missing pairs in $S$, and write $R=H-S$. As in the finite proof, $R$ has independence number at most $t-1$, and deleting $S$ costs $B(s)+P$ edges, where $P=e(S,R)-D\ge D$. We use
$$
                       B(s)+k(k-s)=B(k)+B(k-s+1)
$$
when $s\le k$.

## Proof of 1

Induct on $t$. The hypotheses are impossible for $t=1$. If $s\le k$, then $R$ has $(t-1)k+(k-s+1)$ points. It cannot have $t-1=1$, and otherwise Brouwer's bound on $R$ shows that $B(k-s+1)+P\le0$. Thus $s=k$, $S$ is a clique, and induction applies to $R$.

If $s\ge k+1$, the degree sum gives $k(kt+1)\le tk(k-1)+4k-2$, so $t=2$. The complement is triangle-free with maximum degree at most $k$, since every neighborhood is independent there. It has at least $k^2+1$ edges, so the sum of degree deficits from $k$ is at most $k-2$. At least $k+3$ vertices therefore have degree $k$, and two of them are adjacent in the complement. Their two neighborhoods are disjoint independent sets there, proving 1.

## Proof of 2

Again induct, the case $t=1$ being immediate. If $s<k$ the same bound gives $B(k-s+1)+P\le1$, so $s=k-1$. Apply 1 to $R$.

Suppose $s=k$. If $S$ is a clique, use induction. Otherwise $P\ge1$. If $R$ partitions into $t-1$ cliques we are done since all must have size $k$. In the remaining case $t\ge3$ and Brouwer gives $e(R)\ge (t-1)B(k)+k-1$. Thus $P=D=1$. There is a missing pair in $S$ with at most two neighbors in $R$ in total. At least $(t-2)k+k-2$ vertices of $R$ avoid that pair, and on them the independence number is at most $t-2$. The ordinary Turán bound therefore gives
$$
                 e(R)\ge (t-2) B(k)+k(k-2)>(t-1)B(k)+k-1,
$$
a contradiction.

If $s\ge k+1$, summing degrees gives $t=2$ and equality, so $H$ is $k$-regular on $2k$ vertices. Its complement is triangle-free and $(k-1)$-regular. It is bipartite by the shortest odd cycle argument of Section 2 of [the finite proof](finite-proof.md), since $5(k-1)>4k$. This finishes 2.

## Using the estimate

On $kr$ or $kr+1$ vertices a $k$-clique in another color is an independent $k$-set in the selected color. The value called `other` in the calculation bounds the least edge count in the other colors. When the relevant inequality above holds, the parameter $q$ in the packing test can therefore be raised to $r-1$ or $r$, respectively. This applies inside each step of the iteration using $q\lambda$.

