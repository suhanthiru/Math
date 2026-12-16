# Leaving two rows unrestricted

**Research draft, 15 December 2026.** This is a sequel to [the matching argument](one-row.md). The new step counts independent triples after removing selected vertices. It uses only the elementary missing-pair inequality and its consequence on larger sets.

Use the same setup with $2\le k\le r$, $kr+1$ vertices, independent pivots and supports of size one or two. All adjacency here is in the selected color. Put $w=r-1$, $B(t)=t(t-1)/2$. Given an integer $b\ge1$, define

$$ S=\left\lfloor\sqrt{3(w+\max(1,(b-1)^2))}\right\rfloor,\quad
 Q=r-b-S,\quad P=b(b+1)+B(b),\quad L=Q-P-6. $$

**Claim.** Suppose $L>0$, $(b+1)^2+B(b+1)<w$ and there is an integer $t\ge2b$ such that

$$ (t-2b+2)L>b\big(2w+2P+t(t-1+w-Q)\big),\qquad
9rB(t-1)<w(3r-4). \tag{1} $$

Then at least **three** of the deficits $b_i=r-|C_i|$ exceed $b$. For instance $(r,b,t)=(56,1,7)$ satisfies these tests. A simple sufficient condition is $w\ge81b^2$.

## Blocking triples

Suppose only indices 1 and 2 can have deficit above $b$. Call the others light. As in [the matching argument](one-row.md), assign every double supported on two light indices to a row in which it misses at most $b+1$ members. If $a_i$ are assigned to light index $i$, then $a_i\le b_i$ by $(b+1)^2+B(b+1)<w$. The enlarged row $X_i$ has $r-h_i$ points, $h_i=b_i-a_i$, and $W(X_i)\le P$, where $W$ counts missing pairs.

After removing the enlarged light rows the remaining set $Y$ has

$$ |Y|=2r+1+\sum_i h_i. $$

Each point in $Y$ has at most one light index in its support. For an independent triple in $Y$, at most three light indices occur in the union of its supports. Keep the other light pivots. In each affected light clique consider the members avoiding all three points. If each of these lists has more than $S$ members, choose one member uniformly and independently from each. Each cut has at most $w+\max(1,(b-1)^2)$ edges by the missing-pair inequality for the union of the two cliques. Hence the expected number of edges among the representatives is strictly below one. The triple, representatives and kept pivots give $k+1$ independent points. This is also immediate if no light indices are affected.

Consequently for every independent triple there is some light $i$ at which the three numbers of contacts into $C_i$ sum to at least $Q$.

## Selecting a deletion for one light index

For the fixed index write $h=h_i$ and order $Y$ by decreasing numbers $u_1\ge u_2\ge\cdots$ of contacts into $C_i$. Using $W(X_i)\le P$ and applying $W(U)\ge w(|U|-r)$ to $X_i$ together with the first $j$ vertices gives

$$ \sum_{\ell=1}^j u_\ell\le wh+P+(1-h)j+B(j). \tag{2} $$

If $u_{h+1}+u_{h+2}+u_{h+3}<Q$, delete the first $h$ points, leaving no triple with sum at least $Q$ at this index. This always applies at $h=0$ by (2) with $j=3$.

Otherwise $h\ge1$. Put $g=w-u_h$. Applying (2) with $j=h+3$ shows

$$ h(w-g)+Q\le wh+P+(h+3)(4-h)/2\le wh+P+6, $$

so $g\ge L/h\ge L/b$. Delete only the first $h-1$ points. In any remaining triple summing to at least $Q$, its two largest entries must both be at least $(Q-u_h)/2=(g-w+Q)/2$. There are fewer than $t$ remaining vertices meeting this threshold. Indeed, otherwise (2) with $j=h-1+t$ bounds the sum of the first $t$ remaining entries by

$$ w+(h-1)g+P-B(h)+B(t). $$

Comparing with $t(g-w+Q)/2$ gives

$$ (t-2b+2)L/b\ \le\ (t-2h+2)g
 \le 2w+2P+t(t-1+w-Q), $$

contrary to (1). Thus all such triples contain a pair from a fixed collection of at most $B(t-1)$ pairs.

## Counting triples

Perform all the deletions simultaneously. If the second case occurs $D$ times then at least $2r+1+D$ vertices remain. Restrict to exactly $m=2r+1+D$ of them. We have $D\le k-2$, so $m\le3r$. Every independent triple contains one of at most $D B(t-1)$ specified pairs. Thus there are at most $3rD B(t-1)$ independent triples.

Let $M$ be the graph of missing pairs on these $m$ vertices. Each other color has at least $2m-3r$ edges by complementary Turán. For each vertex of $M$ its neighborhood of size $d$ contains at least $w(d-r)$ edges of $M$. Summing this inequality counts triangles three times. Thus the number of independent triples in the selected color is at least

$$ \frac{w}{3}\big(2w(2m-3r)-rm\big)
 =\frac{w}{3}\big(r-4+(3r-4)D\big). $$

This exceeds the preceding upper bound by (1), including when $D=0$. This proves the claim.

## A simpler range

For $w\ge81b^2$ take $t=7b$. Then $S\le1.75\sqrt w$, $w-Q\le1.87\sqrt w$, $P\le2b^2$, and $L\ge w-1.87\sqrt w-2b^2-6$. The first inequality of (1) follows from

$$
(5b+2)(w-1.87\sqrt w-2b^2-6)>
b(2w+4b^2+7b(7b+1.87\sqrt w)).
$$

To check this, divide the difference by $b w$ and set $\sqrt w=9b$, where the result is smallest. The lower bound is positive for $b\ge1$. The second inequality of (1) follows from $B(7b-1)<24.5b^2$, $w\ge81b^2$ and $r\ge82$. The two other hypotheses follow immediately as well.
