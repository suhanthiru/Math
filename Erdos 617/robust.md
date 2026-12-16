# A local assertion that tolerates extra edges

**Research draft, 15 December 2026.** Write $w=r-1$, $B(t)=t(t-1)/2$. Start with a coloring in which every color has independence number at most $r$. In a selected color on $hr+z$ vertices, add an arbitrary set of $E$ edges to obtain $G$.

**Claim.** If $h\ge2$, $r\ge20h^2$, $1\le z\le r$ and $4E\le wz$, then $\alpha(G)>h$.

The point of allowing extra edges is that a short list of forbidden pairs can be excluded when looking for an independent set. This permits a reduction from arbitrarily many rows to a few rows, described below.

## Selecting independent pivots in the modified graph

Suppose $\alpha(G)\le h$. For any $U$ let $E(U)$ count the added edges inside $U$. Missing pairs in $G$ satisfy

$$ W(U)\ge w T(|U|,r)-E(U)\ge w(|U|-r)-E(U), \tag{1} $$

where $T$ denotes the complementary Turán minimum. At $n=hr+z$ it gives

$$ e(G)\le h B(r)+r B(h)+hz+B(z)+E. $$

Put $\Delta=e(G)-h B(r)-(r-1/2)z$. This is nonnegative by the quadratic Turán bound, so

$$ 0\le\Delta\le r B(h)-(r-h)z+z^2/2+E. $$

Using $h\le r/40$, $B(h)\le r/40$ and $z\le r$ gives $z\le r/9$. Substituting this bound for $z$ in the factor $z/2$ of the quadratic term gives $z<0.04r$. In particular $E\le0.01r^2$ and $\Delta\le rB(h)$.

Partition by deleting minimum-degree closed neighborhoods successively, as in the elementary proof of [Füredi's stability theorem](https://arxiv.org/abs/1501.03129). The chosen centers are independent, so at most $h$ parts are used. Pad by empty sets if needed. In each part of size $s_i$, each missing pair costs at least two edges to later parts by minimum degree, counting endpoints. Thus if $F$ is the total number of edges crossing parts, then

$$ \Delta\ge \frac12\sum_i(s_i-r)^2+F/2. $$

Every $s_i\ge(1-1/\sqrt{20})r>0.776r$ and $F\le r^2/20$. Choose one point uniformly and independently per part. With probability at least $1-F/(0.776r)^2$ they are independent. Their expected sum of degrees to other parts is at most $2F/(0.776r)$. Conditioning on independence gives a choice of $h$ independent pivots with this degree sum at most

$$ \frac{0.1r}{0.776-0.05/0.776}<0.145r. $$

## Private cliques and remaining vertices

As in [the local proof](local.md), assign the vertices with just one pivot in their closed neighborhood to the corresponding private clique $C_i$. Maximality of the pivot set ensures that each remaining vertex sees at least two pivots. Each therefore accounts for at least one of the crossing incidences counted above. The number $m$ of these visitors is at most $0.145r$.

Write $b_i=r-|C_i|$, now allowing negative values. By (1), $\sum_i(-b_i)_+\le E/w\le z/4$, since the cliques are disjoint. Thus for $D=\sum b_i=m-z$, we have $\sum_i(b_i)_+\le m$. Apply the first inequality in (1) to the union of the cliques using $T(n',r)\ge(h-1)n'-r B(h)$ for its order $n'=hr-D$. Subtracting the internal edges of all the cliques gives the following upper bound on their crossing edges.

$$ rB(h)-(h-1)D+\frac{D^2-\sum b_i^2}{2}+E
\ \le\ \left(\frac1{40}+\frac{0.01}{40}+\frac{0.145^2}{2}+0.01\right)r^2
\ <\ (0.22r)^2. $$

Here $D\ge-z/4\ge-0.01r$.

We give the rest of the count to check how often an added edge is used. Assign every visitor to the private clique it misses least, breaking ties arbitrarily. Call the number of misses $p$. If the product of the two smallest miss counts exceeded $(0.22r)^2$, uniform choices among the missed members would have expected number of edges below one, giving $h+1$ independent points with the visitor. Thus $p\le0.22r$, and if $p>0$ its second smallest miss count is at most $(0.22r)^2/p$.

Write $B_i$ for a private clique enlarged by its $c_i$ assigned visitors. For $y\in B_i$ put

$$ A(y)=\max_{j\ne i}\big(b_j+|N_G(y)\cap C_j|\big). $$

Mark $y$ if $A(y)\ge0.39r$ and send it as an arrival to one maximizing $j$, retaining it in $B_i$. For each nonadjacent pair in $B_i$, one endpoint is marked. Otherwise in each other clique more than $0.22r$ vertices avoid both, so independent representatives from them extend the pair. For just one other clique choose any available member.

For a marked visitor $A(y)-p\ge0.31r$. This is immediate if $p\le0.08r$. Otherwise use $A(y)\ge r-(0.22r)^2/p$, since $1-0.22^2/x-x$ is increasing from a value above $0.31$ on $0.08\le x\le0.22$. Of all arrivals at any index, fewer than $0.20r$ come from original cliques. Each needs at least $(0.39-0.145)r$ crossing edges, and all cuts together have fewer than $(0.22r)^2$ edges.

Let $a_i$ be the number of marked visitors in $B_i$, and $l_j$ the number of arrivals at $j$. In particular, for $i\ne j$,

$$ l_j\le0.20r+a_i+m-c_i-c_j. $$

Charge each marked member of $C_i$ at most $c_i$ for missing pairs in $B_i$, and each marked visitor at most $p+c_i-(a_i+1)/2$. This covers every missing pair, counting pairs of marked visitors in halves. On the other hand (1) for the set $U_j$ consisting of $B_j$ with all its arrivals gives

$$ W(B_j)\ge w(c_j-b_j)-E(U_j)
+\sum_{y\text{ arriving at }j}\big(A(y)-c_j-(l_j+1)/2\big). $$

For a visitor arriving from $i$ the term here exceeds its charge by at least

$$ 0.31r-c_i-c_j-(l_j-a_i)/2\ge(0.31-0.145-0.10)r>0. $$

For an original clique member the difference is at least $(0.39-1.5\cdot0.145-0.10)r-1/2>0$, using $l_j\le0.20r+m-c_j$. Each vertex is in at most two of the $U_j$, so $\sum E(U_j)\le2E$. Summing the lower bounds leaves at least $wz-2E>0$ beyond all charges. This is impossible and proves the claim.

## A consequence for the ordered deficits

Use the original, unmodified graph in the clean pivot setup of [the matching argument](one-row.md) with $2\le h\le k\le r$. Suppose at most $h$ deficits exceed an integer $b\ge1$. Leave $h$ indices unrestricted, call the others light, and put

$$ S=\left\lfloor\sqrt{B(h+1)(w+\max(1,(b-1)^2))}\right\rfloor,\quad
Q=r-b-S,\quad P=b(b+1)+B(b),\quad L=Q-P-B(h+2). $$

This is impossible if $r\ge20h^2$, $(b+1)^2+B(b+1)<w$, $L>0$, and some integer $t>h(b-1)$ satisfies

$$ (2t-2h(b-1))L> bh\big(2w+2P+t(t-1)\big)+2bt(w-Q),\qquad 4B(t-1)\le w. \tag{2} $$

Indeed, assign light–light doubles as in [the two-row proof](two-rows.md), leaving $hr+1+\sum h_i$ vertices in $Y$. Here $h_i$ is the remaining deficit in light row $i$. Every independent $(h+1)$-set in $Y$ must have at least $Q$ contacts in total to some light clique, by the same transversal argument with up to $h+1$ lists. For each light row order the vertices by their numbers $u_j$ of contacts. If the first $h+1$ entries after the first $h_i$ have sum less than $Q$, delete the first $h_i$ vertices. Otherwise $h_i\ge1$ and $h_i(w-u_{h_i})\ge L$, by (2) of the two-row proof at $j=h_i+h+1$, since

$$ (1-h_i)(h_i+h+1)+B(h_i+h+1)=B(h+2)-B(h_i). $$

Delete $h_i-1$ vertices in this latter case. Any remaining $(h+1)$-set with sum at least $Q$ has its two largest entries both at least $(Q-u_{h_i})/h$. Write $g=w-u_{h_i}\ge L/b$. If at least $t$ remaining entries were this large, the prefix bound would give

$$ t(g-w+Q)/h \le w+(h_i-1)g+P+B(t), $$

contrary to (2). Add all pairs among the fewer than $t$ vertices that meet the threshold. If this case occurs $D'$ times, the remaining order is at least $hr+1+D'$ with $D'\le k-h$. Restrict to that order and use the first claim with $z=1+D'$ and $E\le D'B(t-1)$. It gives a forbidden independent $(h+1)$-set even after the additions, as claimed.
