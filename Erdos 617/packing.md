# An independence and packing bound

This note gives a lemma for general graphs and applies it to a putative counterexample to Erdős 617. It develops the minimum-degree deletion method used by [Larmer](https://github.com/jacklarmer/erdos-617/blob/main/cutoff8.md) with an extra vertex-cover argument. No originality claim is intended.

## General lemma

Let $g\ge3$ be an integer. In a simple graph $J$ with clique number at most $g+1$, let $q$ be the maximum number of vertex-disjoint $(g+1)$-cliques. Then

$$
(3g+1)|J|-2e(J) \le 2g(g+1)\alpha(J)+(g+1)q.
$$

Here $|J|$ counts vertices. In particular the $q$ term vanishes when the clique number is at most $g$.

### A cover estimate

Let $M$ be a nonempty graph of vertex cover number $c$. Give each vertex $x$ a real number $f_x\ge d_M(x)$ with $f_x+f_y\ge L>0$ for every edge. Put $P=\sum_x f_x-e(M)$. Then

$$
P\ge (c+1)L/4,\qquad
P\ge cL/2-\binom c2\quad\text{if }2c\le L.
$$

For the first inequality, choose $0<t<L/2$ uniformly. Count vertices with $f_x\ge L-t$ twice and vertices with $t\le f_x<L-t$ once. If the second set is empty the first covers the edges, so the count is at least $2c$. Otherwise the first set plus all but one vertex of the second set is a cover, since a vertex of weight below $t$ has no neighbor outside the first set. Hence the count is at least $c+1$. Its expectation is $\sum_x 2\min(f_x,L)/L$. Also $\sum_x f_x\ge 2e(M)$.

For the second inequality take a minimum cover $C$. Its members with $f_x<L/2$ are independent, so they have a matching into the complement of $C$. Indeed any subset with fewer neighbors there could be replaced by those neighbors in the cover. For a matched pair $x\in C,y\notin C$,

$$
f_x+f_y-d_M(y)\ge L-c\ge L/2.
$$

Each remaining cover member has weight at least $L/2$. Now use
$P=\sum_{x\in C} f_x+\sum_{y\notin C}(f_y-d_M(y))-e(M[C])$.

### Proof of the general lemma

Induct from the empty graph. Choose a minimum-degree vertex $v$ and write $S=N[v]$, $s=|S|=g+u$. Let $M$ consist of the missing pairs on $S$. For $x\in S$ let $f_x$ count its neighbors outside $S$, so $f_x\ge d_M(x)$ by minimum degree. Deleting $S$ removes $\binom{s}{2}+P$ edges and reduces the independence number by at least one. The left-hand side drops by

$$
2g(g+1)+u(g+2-u)-2P.
$$

This suffices whenever $2P\ge u(g+2-u)$, in particular outside $1\le u\le g+1$.

If $S$ contains a $(g+1)$-clique then the packing number also drops by at least one. **For $u=1$** the extra $g+1$ suffices immediately. For $u\ge2$ we still need to account for $u(g+2-u)-(g+1)=(u-1)(g+1-u)$. In this case put $b=u-1$. In the absence of a $(g+1)$-clique put $b=u$. We have $c\ge b$ since removing a cover of $M$ leaves a clique. The required amount for $2P$ in either case is $b(g+2-b)$ **or less**.

If some missing pair $x,y$ has $f_x+f_y\le \lfloor4g(g+1)/(2g+2-u)\rfloor-s$, delete $S$ and the outside neighbors of that pair. The drop in independence number is at least two. Each deleted vertex costs at most $3g+1-(s-1)=2g+2-u$ on the left by the minimum degree bound, so the total cost is at most $4g(g+1)$.

Otherwise every missing pair has weight sum at least

$$
L=g+1+\left\lfloor\frac{u(u-2)}{2g+2-u}\right\rfloor.
$$

For $u=1$ a missing pair gives $P\ge L-1=g-1$ by counting its two degrees with their common edge counted once. This suffices for $g\ge3$. For $u\ge2$ use the cover estimate with $L_0=g+1\le L$. If $2c\le L_0$, then $2P\ge c(g+2-c)\ge b(g+2-b)$. Otherwise $2P\ge(c+1)(g+1)/2\ge (g+2)^2/4$ since $c\ge(g+2)/2$. This completes the induction.

## Application

Suppose a set of $n$ vertices has independence number at most $k\ge4$ in a specified color $G$. Every clique in another color is independent in $G$. The other $r-1$ color graphs on this set all have independence number at most $r$. Apply the lemma with $g=k-1$ in a least frequent one of those colors. There are at least

$$
\left\lceil\frac{(3k-2)n-2k(k-1)r-[n(n-1)-2e(G)]/(r-1)}{k}\right\rceil
$$

pairwise disjoint independent $k$-sets in $G$. All are monochromatic cliques of the same other color. This works even when $k<r$ and the full-size pivot argument does not directly apply. Between any two such sets the $G$-edges contain a perfect matching, since a Hall violation gives an independent $(k+1)$-set.
