# A packing estimate for the full color classes

**Research draft, 15 December 2026.** This uses the minimum-degree potential idea of [Larmer](https://github.com/jacklarmer/erdos-617/blob/main/cutoff8.md). The proof below uses the complementary Turán bound also for deletions of several vertices' neighborhoods at once. It is separate from the [general packing estimate](packing.md), which needs no coloring hypothesis and can be applied at a different clique size.

## Statement

Let $r=g+1\ge4$ and suppose all colors have independence number at most $r$. If $J$ is any induced subgraph in one color, write $q$ for the maximum number of disjoint cliques of size $r$ in $J$. Then

$$ (4g-3)|J|-2e(J)\ \le\ g(3g-2)\alpha(J)+(2g-3)q. \tag{1} $$

Consequently, if $e(J)\le r(r^2+1)/2$ on $r^2+1$ vertices, then

$$ r-q\le \frac{g^2-g+5}{2g-3}. \tag{2} $$

The same upper bound holds for the minimal index $k$ of [the finite argument](finite-proof.md). In particular for $r\ge15$ that index is **strictly below $r/2$**. This restriction alone does not settle the problem.

## Proof

Write $B(t)=\binom t2$ and let $T(m,r)$ be the complementary Turán minimum at independence at most $r$. Any set of $m$ vertices induces at most $B(m)-gT(m,r)$ edges in the selected color. For integer $h\ge1$ the piecewise linear formula for $T$ gives $T(m,r)\ge hm-rB(h+1)$. Thus for $m=hg+z$ the number of induced edges is at most

$$ \frac{hg^2+h^2g+z(z-1)}2 . \tag{3} $$

In particular, the number of missing pairs in a set of $m$ vertices is at least $g(m-r)$.

Induct on $|J|$, with the empty graph immediate. Choose a minimum-degree vertex $v$, let $S=N[v]$, and put $s=|S|=g+u$. Let $M$ be the graph of missing pairs in $S$, discarding the isolated $v$. For $y\in S$ let $f_y$ count its neighbors outside $S$. Minimum degree gives $f_y\ge d_M(y)$, with $d_M(v)=0$. Put

$$ P=\sum_{y\in S} f_y-e(M). $$

We have $P\ge e(M)$, and for any $A\subseteq S$ we also have $P\ge\sum_{y\in A} f_y-e(M[A])$. Indeed the sum over $S\setminus A$ covers all edges not internal to $A$. Deleting $S$ removes $B(s)+P$ edges and lowers the left side of (1) by

$$ g(3g-2)+u(2g-2-u)-2P. $$

The independence number drops by at least one. We are therefore done if $u\le0$ or if $u(u+2)\ge2g$, using $P\ge g(u-1)$ in the latter case. If $S$ contains an $r$-clique, the packing number also drops by at least one and the same bound on $P$ suffices for all $u\ge1$, since $2g-u(u+2)\le 2g-3$. It remains to treat

$$ u\ge1,\qquad u(u+2)<2g,\qquad \omega(J[S])\le g. \tag{4} $$

### Deleting several neighborhoods

For $h$ independent vertices in $S$, we can delete $S$ and their outside neighbors to lower the independence bound by $h$. If that deletes $m$ vertices, at least $m(s-1)$ minus the number of edges internal to those vertices are removed. For any given upper bound $m_0=hg+z\ge m$ we may bound the drop on the left of (1) by

$$ (4g-3-2(s-1))m_0+hg^2+h^2g+z(z-1). $$

Indeed the coefficient $2g-1-2u$ is nonnegative in (4), and $B(m)-gT(m,r)$ is nondecreasing in $m$, since its successive differences are $m-g\lfloor m/r\rfloor\ge0$. Now apply (3) at $m_0$. Subtracting $hg(3g-2)$ from the displayed bound gives

$$ (2g-2-2u+z)z-gh(2u-h-1). \tag{5} $$

If this is nonpositive, induction finishes the proof. For any $h$-clique of $M$, $s$ plus the sum of the $f_y$ over the clique is an upper bound on $m$.

For $u=1$, take a missing pair. If the sum of the two $f_y$ is at most $g-1$, deleting at most $2g$ vertices costs at most $2g(3g-3)$ on the left by the minimum degree alone. Otherwise $P\ge g-1$ suffices. We can therefore assume $u\ge2$.

The following table lists choices of $m_0$, the value of (5), and a lower bound on the sum of $f_y$ on every $h$-clique of $M$ when the deletion does not finish the proof.

| $h$ | Range | $m_0$ | Value of (5) | Required sum |
|---:|:---|:---|:---|:---|
| 2 | $u\ge2$ | $2s-3$ | $-5(2u-3)$ | $s-2$ |
| 3 | $2\le u\le8$ | $3s-6$ | $3(u-8)(u-2)$ | $2s-5$ |
| 3 | $u\ge9$ | $3s-9$ | $-6g+3u^2-42u+99$ | $2s-8$ |
| 4 | $u=3$ | $4s-10$ | $-12$ | $3s-9$ |

The entry for $u\ge9$ is negative by (4).

### Packing missing edges and triangles

We claim $M$ has a matching of size $u$. It has cover number at least $u$ by (4) and at least $g(u-1)$ edges. If its matching number is at most $u-1$, the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf) gives a set of $i\le u-2$ vertices whose deletion leaves components with the sum of the floors of their half-orders at most $u-1-i$. The cover bound rules out $i=u-1$. Since $B(2t+1)$ is superadditive for nonnegative integer $t$, we would have

$$ e(M)\le B(s-1)-B(s-1-i)+B(2u-2i-1). $$

This is convex in $i$. Its endpoint values are $(2u-1)(u-1)$ and $g(u-2)+B(u-1)+3$. Both are strictly below $g(u-1)$ by (4), proving the claim.

Start with $u$ disjoint edges. Whenever two remaining edges have at least three edges of $M$ between their endpoint sets, replace them by one triangle on three of their four vertices. At the end let $a$ be the number of remaining edges and $b$ the number of triangles, so $a+2b=u$. Let $A$ contain their vertices. Among the $2a$ endpoints there are at most $a+2B(a)=a^2$ edges. Hence

$$ e(M[A])\le a^2+6ab+B(3b). $$

Write $C=5$ for $u\le8$ and $C=8$ for $u\ge9$. By the table,

$$ P\ge a(s-2)+b(2s-C)-a^2-6ab-B(3b). $$

Subtracting the required $u(2g-2-u)/2$ gives

$$ \frac{a(a-2)}2+\frac{3b(b-1)}2+(5-C)b. $$

For $u\ge9$, this is nonnegative for $b\ge4$, and for $b\le3$ use $a\ge9-2b$. For $2\le u\le8$ it is nonnegative except at $a=b=1$. Here $u=3$, and the shortfall is only $1/2$. Any missing edge between the two groups in $M$ saves one. Otherwise $M[A]$ is complete, so a four-clique from it gives $P\ge3s-9-6=3g-6$, which suffices. This proves (1).

## Consequences

Use $\alpha(J)\le r$ and $2e(J)\le r(r^2+1)$ in (1) for the full graph of a least frequent color. Rearrangement gives (2). For a minimal $kr+1$-vertex subgraph with the edge budget $2e\le kr(r-1)+r(r+1)$ and no $r$-clique, use $q=0$ and $\alpha\le k$ in (1). This gives $(2g-3)k\le g^2-g+5$ directly. For $g>13$, twice the numerator is strictly below $(g+1)(2g-3)$.
