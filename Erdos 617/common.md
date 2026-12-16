# Simultaneous extensions from nearly complete neighborhoods

**Research notes, 16 December 2026.** This is a second version of [neighborhood deletion](neighbors.md), with a budget that bounds the degree sum even when the order is strictly larger than $hr+1$. It gives necessary conditions on a hypothetical coloring. The last argument uses a simultaneous choice from many private cliques.

## The two budgets

Suppose a balanced coloring exists for $r\ge15$. Put $w=r-1$ and $B(t)=t(t-1)/2$. Fix the sparsest color $G$ and an integer $k<r/2$ as supplied by [the finite reduction](finite-proof.md) and [the full-clique bound](full-lines.md). Thus some induced graph on $kr+1$ vertices has independence at most $k$ and at most $kB(r)+B(r+1)$ edges.

Fix a real number $0<\gamma\le w$. Take an induced subgraph of $G$ and add $E$ edges to obtain $J$. Choose $h$ least subject to
$$
 \alpha(J)\le h\le k,\qquad n=|J|=hr+z,\qquad E<\gamma z,\qquad
 S=\sum_{x\in J}a_x=2e(J)-wn\le r^2+1,
 \qquad a_x=|N_J[x]|-r.                                           \tag{1}
$$
The graph at $h=k,\ z=1,\ E=0$ qualifies. We have $z\ge1$ and $h\ge2$, since the missing-pair bound in $G$ gives $W_G(U)\ge w(|U|-r)$, where $W$ counts internal nonedges. Also $s=\min a_x\ge1$. Indeed if $s\le0$, delete a closed minimum neighborhood of size $r+s$ to lower the independence bound by one. Then delete $-s$ more points successively of maximum degree, each of degree at least $r$ by the order and independence bound. The deletion removes at least $B(r+s)-sr\ge B(r)$ edges, so $S$ does not increase. This contradicts minimality. In particular, deleting any $jr$ points, $1\le j<h$, cannot leave independence at most $h-j$, by the same argument since at least $jr^2/2$ edges are removed. We have $\alpha(J)=h$.

There is a useful tradeoff between (1) and neighborhood deletion. Suppose deleting a set $U$ of order $r-t$ and adding at most $C$ edges leaves a graph of independence at most $h-1$. Let $A(U)$ count old added edges with at least one end in $U$. The following two conditions cannot hold together.
$$
 C\le\gamma t+A(U),\qquad
 C\le (r-t)t/2+\sum_{x\in U}a_x+W_J(U).                           \tag{2}
$$
The first preserves the bound on added edges. For the second, subtract the number of edges internal to $U$ once from its degree sum to count all removed edges, and apply (1). This works also for $t<0$.

## A supply of independent sets

The packing bound in the *other* colors can still be used when $J$ has additional edges. For $h\ge4$ there are at least $q$ disjoint independent $h$-sets in $J$, where
$$
 q=\max\left(1,
 \left\lceil
 \frac{(3h-2)n-2h(h-1)r-[n(n-r)-S+2E]/w-hE/w}{h}
 \right\rceil\right).                                             \tag{3}
$$
To see this, take the original graph of any alternative color on these $n$ vertices. Let $e_i$ be its edge count and $E_i$ the number of those edges added to form $J$. As long as a clique of size $h+1$ exists in the alternative color, some edge of that clique is among the additions by $\alpha(J)\le h$. Delete one endpoint of such an edge. Each deletion reduces $(3h-2)n-2e_i$ by at most $h-2$ since the vertex had degree at least $h$. Call the number of deletions $u_i\le E_i$. Apply [the packing lemma](packing.md) with $g=h-1$ to the remaining graph in this color, whose independence number is at most $r$. At most $E_i-u_i$ members of its packing can fail to be independent sets of $J$. Thus the loss in the packing inequality is at most
$$
                  (h-2)u_i+h(E_i-u_i)\le h E_i.
$$
Average over the $w$ alternative colors using $\sum_i E_i=E$ and $\sum_i 2e_i=n(n-r)-S+2E$. This proves (3).

Choose independent pivots $v_1,\ldots,v_h$ minimizing $T=\sum b_i$, with $b_i=a_{v_i}$. A private clique $C_i$ consists of points whose closed neighborhoods meet just $v_i$ among the pivots, including $v_i$ itself. It is a clique by the independence bound and $a_x\ge b_i$ there by single replacement. Write $d_i=r-|C_i|$, which can be negative, and let $m$ be the number of remaining points. We have
$$
 \begin{aligned}
   q(T-hs)&\le S-ns,\qquad m=z+\sum d_i\le T-z,\\
   w\sum(-d_i)_+&\le E,\qquad
   \sum_i \sum_{x\in C_i}(a_x-b_i)\le S-ms-\sum_i(r-d_i)b_i .
 \end{aligned}                                                    \tag{4}
$$
Use $q=1$ when $h<4$. The first inequality sums the excess above $s$ on the disjoint sets. The bound on $m$ counts contacts to the pivots with at least two per remaining point. The negative deficits cost old added edges by the missing-pair bound in $G$ on the disjoint $C_i$.

## Finding a block at a single pivot

For a pivot abbreviate $b=b_i,\ d=d_i,\ C=C_i,\ v=v_i,\ N=N_J[v]$. Fix an integer $a\ge b$ and take
$$
              L=\{x\in C:a_x\le a\},\quad p=|C|-|L| .
$$
Of course $p(a+1-b)\le\sum_{x\in C}(a_x-b)$. Call a point in $N$ exceptional if it misses a member of $L$ in $J$, and denote the set of such points by $T_0$. All are outside $C$.

We claim that if
$$
 (b+1)(a+d)+B(b+1)\le \min(\gamma,3(r-1)/2),                    \tag{5}
$$
then $|T_0|\le b$. Otherwise take $b+1$ exceptional points and choose for each a missed member $x\in L$ as witness. The witness has at most $a+d$ neighbors outside $N$ because it sees all of $C$. Delete the rest of $N$, complete the kept $b+1$ points to a clique and join each to all its witness's neighbors outside $N$. As in [the witness argument](neighbors.md), any independent set then extends in $J$ by $v$ or by a witness. This contradicts (2) at $t=1$. Moreover, once $|T_0|\le b$, every $x\in L$ sees all of $N\setminus T_0$, so its outside degree is at most $a$.

Write $j=b-|T_0|$ and $U=N\setminus T_0$, of size $r+j$. Then $L$ is complete to the rest of $U$ and each of its points has at most $a$ neighbors outside $U$. With $P_j=(b-j)a+B(b-j)$, if
$$
                  P_j\le b(r-d)-(r+j)j/2,                       \tag{6}
$$
the same deletion argument applied to $U$ with witnesses for $T_0$ proves
$$
             A(U)<P_j+\gamma j,\qquad
             (w-\gamma)j < B(d+p+j)+P_j .                      \tag{7}
$$
Indeed (6) ensures the second condition of (2) using $C\subset U$. For the second inequality, use $wj\le W_G(U)\le W_J(U)+A(U)\le B(d+p+j)+A(U)$.

Consequently, if (6) holds for all $0\le j\le b$, and $(w-\gamma)j\ge B(d+p+j)+P_j$ for all $1\le j\le b$, we have $j=0$. In that case
$$
    |U|=r,\quad W_J(U)\le B(d+p),\quad A(U)\le\lceil P_0\rceil-1 .
                                                                    \tag{8}
$$
For example, to check the last comparison on $1\le j\le b$, the difference of the right side and left side is convex in $j$, so testing $1,b$ suffices.

## Simultaneous extension

The next test also applies to blocks found by other means. Take $t$ indices, $1\le t\le h$, with pairwise disjoint private subsets $L_i\subset U_i$ as above, $|U_i|=r$, and with $L_i$ disjoint from every other $U_j$. The blocks $U_i$ themselves may overlap. For the blocks just constructed the disjointness follows from $U_j\subset N_J[v_j]$. Suppose each vertex in every $L_i$ has at most $a$ neighbors outside $U_i$, where $a$ is a common positive integer. Put
$$
      l=h-t+1,\qquad M_i=W_J(U_i)+A(U_i).
$$
There must be at least one selected index for which
$$
 T_{\rm bal}\left((|L_i|-2a+1-l)_+,M_i\right)\le B(l).          \tag{9}
$$
Here $T_{\rm bal}(s,k)$ counts the edges in $k$ balanced cliques on $s$ vertices, with value zero for $s=0$ and infinity when $k=0<s$.

Indeed outside the union of these blocks there is an independent $l$-set $I$ in $J$. For $t=h$ use $z\ge1$, and otherwise enlarge the union to $tr$ vertices and use minimality. Write $e_i$ for the number of edges of $J$ from $I$ to $U_i$. The [missed-colors argument](skipped.md) gives
$$
                     T_{\rm bal}((e_i-l)_+,M_i)\le B(l).
$$
In detail, let $c$ count the old additions on this cut. In the original coloring at least $(e_i-c-l)_+$ contacts with alternative colors are missing at $I$, counted with multiplicity. Balance these into $W_G(U_i)$ parts by (1) of that argument. To reach $(e_i-l)_+$ one can add at most $c$ parts with just one point in each. There are at most $M_i$ parts in all.

If (9) fails for every selected index, $e_i\le|L_i|-2a$ for each. At least $2a$ vertices in every $L_i$ avoid $I$. On these lists use the graph consisting of the edges between different lists. It has maximum degree at most $a$. [Haxell's independent transversal theorem](https://arxiv.org/abs/2305.10595) gives one independent choice in each list, since the list sizes are at least twice that maximum degree. Together with $I$ this gives $h+1$ independent points, a contradiction.

A consequence is a rank condition. With fixed $a$, sort any family of blocks satisfying the disjointness and degree conditions by the largest $l\in\{1,\ldots,h\}$ for which the reverse strict inequality in (9) holds, in decreasing order. Use zero if there is no such $l$. At rank $t$ this number is at most $h-t$. Otherwise use the first $t$ blocks at $l=h-t+1$. Thus one may sum tests over ranks, rather than needing every block to satisfy a single worst-case test. For the blocks in (8) use $|L_i|=r-d_i-p_i$ and the upper bound $B(d_i+p_i)+P_0-1$ on $M_i$.

These are necessary conditions only. The bounds on charges for several exceptional points can be too large to obtain usable blocks.

