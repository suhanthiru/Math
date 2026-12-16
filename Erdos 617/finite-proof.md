# A finite reduction for the Erdős–Gyárfás balanced-coloring problem

**Research draft, 15 December 2026.** The argument and the accompanying integer calculation give a proposed proof for $3\le r\le19$. The graph deductions require mathematical review. The calculation does not resolve the general conjecture.

The aim is to exclude an edge coloring of $K_{r^2+1}$ in which every color graph has independence number at most $r$. We use Turán's theorem, Brooks' theorem, the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf), and [Brouwer's nonpartite refinement of Turán](https://ir.cwi.nl/pub/6791/6791D.pdf), also stated in [Korándi, Roberts and Scott](https://people.maths.ox.ac.uk/scott/Papers/turanstability.pdf). See the [background notes](research_log.md) for prior work. In particular the neighborhood method and private-clique counts follow [Sneiderman's order-twelve argument](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff/proof/order-twelve.md). The disjoint-set estimate used below is proved in [packing.md](packing.md).

## 1. Minimality

Put $w=r-1$, $B(t)=t(t-1)/2$. Write $T(n,k)$ for the number of edges in a union of $k$ cliques as equal as possible on $n$ vertices. This is the minimum possible for independence at most $k$.

Suppose there is a counterexample. Fix a least frequent color and use adjacency for this color only. For any $U$ write $W(U)$ for the number of nonedges within $U$. Then

$$ W(U)\ge w(|U|-r). \tag{1} $$

Indeed, in each other color deleting one endpoint of each edge leaves at most $r$ vertices. In particular any vertex outside an $r$-clique has at most one neighbor in it.

Choose the smallest $k\le r$ for which some induced $H$ has

$$ |H|=kr+1,\quad \alpha(H)\le k,\quad e(H)\le k B(r)+B(r+1). \tag{2} $$

The full graph qualifies at $k=r$ by averaging. We have $k>1$ by (1). The minimum degree of $H$ is at least $r$. Otherwise delete a minimum-degree closed neighborhood of size $s\le r$. This costs at least $B(s)$ edges by summing the degrees on the deleted set and subtracting its internal edges once. The remainder has independence at most $k-1$. Delete $r-s$ more vertices, each time choosing one of maximum degree. Each has degree at least $r$ since the current order exceeds $(k-1)r$ and a graph of maximum degree $r-1$ is $r$-colorable. The total cost is at least $B(s)+r(r-s)\ge B(r)$, contradicting minimality.

Consequently **every** $jr+1$ vertices of $H$ contain an independent $(j+1)$-set for $1\le j<k$. Deleting the other $(k-j)r$ vertices costs at least $(k-j)r^2/2$ edges by the degree bound, enough to apply minimality. For $k=r$ the graph would be $r$-regular by (2). Brooks' theorem applied componentwise gives an $r$-coloring since $r\ge3$ and (1) excludes $K_{r+1}$. This contradicts the order and independence bound. Hence $k<r$. If $H$ contains an $r$-clique, take $k$ independent vertices in its complement in $H$ by minimality. They miss a common vertex in the clique by (1), again impossible.

## 2. Inductive data

Throughout the calculation, $J$ is an induced subgraph of $H$, with $n$ vertices, independence at most $j$ and no $r$-clique. The code uses the name `k` for the current $j$. For $j<k$ we initially have the order bound $N_j=jr$. Set $N_0=0$, $N_1=r-1$. For $r\ge6$ we can take $N_2=2r-1$. Indeed at $n=2r$ the complement of $J$ is triangle-free, with maximum degree at most $r-1$ and at least $r(r-1)$ edges by Turán in the other colors. It is regular of degree $r-1$. It cannot be bipartite by the absence of $r$-cliques in $J$. A shortest odd cycle of length $b\ge5$ is chordless and each outside vertex sees at most two of its vertices. Three or more neighbors would give cyclic gaps of length at least two, one odd, producing a shorter odd cycle. Thus $b(r-1)\le4r$, impossible. This argument also appears in [the local-independence notes, Lemma 2](https://erdosproblems.ai/wiki/research/erdos_617/independent/growing_local_independence_range).

By [the two-pivot argument](two-pivot.md), use $N_2\le2r-2$ for $r\ge17$ and $N_3\le3r-2$ for $r\ge19$, the latter after ruling out the three-row case. These deductions use the independent [full-clique estimate](full-lines.md). An upper bound on $e(J)$ is $B(n)-wT(n,r)$. At $n=jr+1$ subtract a further $w(j-1)$, since each other color graph has clique number at most $j$ and cannot be covered by $r$ cliques. Brouwer's theorem in complementary form gives at least $T(n,r)+\lfloor n/r\rfloor-1$ edges for an independence-at-most-$r$ graph without such a cover, when $n\ge2r+1$. At $j=k$ also take the minimum with (2).

We compute lower bounds $F(j,n)$ on $e(J)$ recursively. For $n>N_j$ use infinity. For $n\le j(r-1)$ the ordinary Turán bound suffices. For larger $n$ minimize over closed minimum-degree neighborhood sizes $s\ge n-N_{j-1}$, using at least $\lceil n(s-1)/2\rceil$ and the deletion cost plus $F(j-1,n-s)$ below. The order and edge bounds for $j<k$ are computed **after** excluding (2) at that index, conditional on it being smaller than the true $k$. To exclude cases with an edge limit $M$, try only $s\le 1+\lfloor2M/n\rfloor$.

## 3. Deletion cost

Write $S=N[v]$ for such a neighborhood, and $R=V(J)\setminus S$. In the graph $D$ of missing pairs in $S$ discard the isolated vertex $v$. Put $f_y=|N(y)\cap R|$ for $y\in S$. Then $f_y\ge d_D(y)$ by minimum degree, and the deletion cost is

$$ B(s)+P,\qquad P=\sum_{y\in S} f_y-e(D)\ge e(D). $$

For any set of endpoints $A\subset S$, $P\ge\sum_{y\in A}f_y-e(D[A])$. For $s<r$ just use $P\ge0$. Otherwise $u=s-r+1$ is a lower bound on the vertex cover number of $D$, so $e(D)\ge W_0=\max(u,w(u-1))$. Every missing pair requires $f_y+f_z\ge L=\max(0,n-s-N_{j-2})$, by removing its neighbors in $R$. Similarly a triangle in $D$ gives $P\ge n-s-N_{j-3}-3$, denoted by $P_3$ (infinite when $j=2$).

If the matching number of $D$ is $h$, necessarily $2h\ge u$ and for some $0\le i\le h$,

$$ W_0\le B(s-1)-B(s-1-i)+B(2(h-i)+1),\qquad i<h\text{ or }h\ge u. $$

Indeed Tutte–Berge supplies $i$ deleted vertices such that the sum of the floors of half the component orders left is $h-i$. A component contributing $t$ has at most $B(2t+1)$ edges, and this function is superadditive. If $i=h$ the deleted vertices form a cover. For every $b$ up to the first possible $h$, choose $b$ matched edges. The endpoint inequality gives

$$ P\ge bL-B(2b),\qquad P\ge\min(P_3,bL-b^2). $$

The latter uses Mantel's theorem on the endpoints when $D$ has no triangle.

**A stronger two-edge estimate.** Suppose there is a two-edge matching, $j\ge3$, $W_0>4$ and $L\ge r$. Let $P_0$ be the premium proved so far. For every minimum-degree root, $R$ has at most $M-B(s)-P_0$ edges if $J$ has at most $M$ edges. Its minimum degree is at least $L-1$ by $N_{j-2}$. Test whether degree $L-1$ is impossible. Deleting a closed minimum neighborhood of size $L$ in $R$ costs at least $B(L)+w(L-r)$, with $F(j-2,n-s-L)$ left. If $L=r$, that neighborhood has a missing pair, giving also a premium of at least $n-s-L-N_{j-3}-1$ from that pair. If either total exceeds the upper bound for $R$, every residual minimum degree is at least $L$.

In this case every edge $yz$ of $D$ with $y$ of minimum degree in $J$ has $f_y+f_z\ge L+1$. Indeed deleting $N[y]$ in $J$ leaves $z$ with at most $f_z+d_D(y)-1=f_z+f_y-1$ neighbors. Call such $y$ low and other vertices high. It suffices to analyze triangle-free $D$, since otherwise the bound $P_3$ applies.

Take any two-edge matching with endpoints $A$. If $t$ of its edges have low endpoints, then

$$ P\ge 2L+t-e(D[A])+\#\{\text{high vertices outside }A\}. $$

This holds since $f_y-d_D(y)\ge1$ for each high vertex. If $P\le2L-4$, all vertices outside $A$ are low. Since $e(D)>4$ some such vertex meets an edge, and this edge can be paired with a disjoint edge of the matching. Applying the same inequality with $t\ge1$ gives a contradiction.

If $L\ge7$ and $W_0>9$, even $P\le2L-3$ is impossible. A three-edge matching would give $P\ge3L-9>2L-3$. Thus the vertices outside $A$ form an independent set in $D$, with at most one high vertex by the inequality. Any nonisolated low vertex there is in a two-edge matching, and the four endpoints of this matching must span four edges by $t\ge1$. They therefore form a four-cycle. Such a low vertex has at least two neighbors in $A$. Two such vertices could be matched to distinct neighbors, giving $t=2$, impossible. This leaves at most six nonisolated vertices in $D$, which have at most nine edges by Mantel's theorem.

## 4. Private rows

For the remaining tests $n=jr+x$, $x\in\{0,1\}$, and $e(J)\le M$. We have $\alpha(J)=j$ by $N_{j-1}$. Put

$$ a=s-r,\quad e_y=d_J(y)-(s-1),\quad E=2M-n(s-1),\quad \gamma=n-2r-N_{j-2}. $$

The $e_y$ are nonnegative and sum to at most $E$. Two nonadjacent $y,z$ have at most $2a+e_y+e_z-\gamma$ common neighbors, by the order bound on their common nonneighbors.

Let $q$ be a guaranteed number of disjoint independent $j$-sets. With the edge floor from Section 3 and the degree sum bound, let $m_0$ bound the fewest edges in an alternative color from above by averaging over those colors. At $x=0$, if $m_0<T(n,r)+j-1$, Brouwer gives $q=r$, since a cover by $r$ cliques of size at most $j$ must partition into $j$-sets. Otherwise, for $j\ge4$ use [the packing lemma](packing.md) with $g=j-1$ in that alternative color, giving

$$ q\ge\left\lceil((3j-2)n-2j(j-1)r-2m_0)/j\right\rceil. $$

One may always take $q=1$.

Choose an independent $j$-set of pivots minimizing $\lambda=\sum e_y$ on that set. Then $q\lambda\le E$, and every vertex has $e_y\le U=E-(q-1)\lambda$, since it is absent from at least $q-1$ of the disjoint sets. For pivot $i$ write $v_i$ for its excess. A vertex's support consists of the pivots in its closed neighborhood. No support is empty. The vertices of support $\{i\}$ form a clique $C_i$ including that pivot, since two nonadjacent members could replace it. Every member has excess at least $v_i$ by single replacement. Write $|C_i|=w-d_i$ with $d_i\ge0$.

The remaining $m$ vertices are called visitors. Write $H_0$ for the sum over visitors of their support sizes minus two per visitor, and $f_i$ for the number incident to pivot $i$. Counting vertices and incidences gives

$$ D=\sum d_i,\quad m=j+D+x,\quad f_i=1+d_i+a+v_i,\quad H_0=j(a-1)+\lambda-2x-D. $$

In particular $0\le f_i\le m$ and $H_0\ge0$. After paying the baseline $v_i$ on every member of $C_i$, at most

$$ E'=E-\sum_i(w-d_i)v_i $$

is left for excesses on visitors and above-baseline excesses on row members.

### A lower bound $W_*$ on the number of missing pairs in any $r$-set

Start with $W_*=1$. If $n-r>N_{j-1}$, every $r$-set $B_0$ has an independent $j$-set outside it. The same is true if

$$ r(s-1)-B(r)+1+F(j-1,n-r)>M $$

by deleting $B_0$. This independent set must cover $B_0$ by its neighbors. Its $h$ members with most contacts send at least $h\lfloor r/j\rfloor+\min(h,r\bmod j)$ edges there, by balancing the $j$ counts with sum at least $r$. Apply (1) to $B_0$ and those $h$ vertices to get

$$ W_*\ \ge\ h\lfloor r/j\rfloor+\min(h,r\bmod j)-B(h+1),\qquad 1\le h\le j, $$

where we take the maximum of these guaranteed bounds and one.

### Assigning visitors

Assign each visitor to a support row it misses fewest members of. For $i$ the assigned row, write $p$ for that minimum miss count, $d=d_i$ and $L_i=\max(0,w-d+\gamma-2a)$. If $d=0$, $p\ge W_*$. If $p>0$, the visitor and any missed row member have at least $w-d-p$ common neighbors, so $p\ge L_i-2U$.

Between two different rows $C_i,C_b$ there are at most $w+d_i d_b$ edges by (1). For a visitor of support size two (a double), let $p,t$ be its two miss counts, $p\le t$. The missed lists are completely joined, since a nonedge would extend the visitor with the unaffected pivots. Thus $p+t\le w$ by the clique bound. Apply (1) to the two rows plus the visitor. With at least $pt$ cross edges this gives

$$ (p-1)(t-1)\le 1+d_i d_b. $$

In particular $p\le1+\lfloor\sqrt{1+d_i d_b}\rfloor$. When $W_*\ge3$, a double meeting a row with zero deficit $d_b=0$ misses at least three there. It therefore misses at most one in the other row, to which it must be assigned. It cannot meet two zero-deficit rows.

For support size $h\ge3$, let $g=w+\max_{b\ne c}d_b d_c$. If $p>0$, the missed lists have no independent transversal, since otherwise it extends the visitor and the untouched pivots. Choosing one member uniformly and independently from each gives $p^2\le g B(h)$ by the union bound. For three lists of lengths $p\le u\le z$ we must also have

$$ puz\le g(p+u+z),\qquad 2w-d-d'-d''-p-u-z\le a+U, $$

where $d',d''$ are the two largest deficits outside $i$. The second inequality compares the visitor's contacts to its degree. The list lengths are at most $w-1$ since their pivots are neighbors. These tests bound $p$ from above for each support size.

### Counting contacts at zero-deficit rows

Use this step when $W_*\ge3$. Call rows with $d_i=0$ light and the others heavy. Visitors of support at least three account for at most $3H_0$ incidences, since $h\le3(h-2)$ for $h\ge3$. Thus there are at least

$$ Z=\max(0,\sum_{\rm light} f_i-3H_0) $$

doubles with one light and one heavy endpoint. Mark any $Z$ of them for the improved miss bound of one.

If a heavy pivot meets all $m$ visitors, then a support of size $h\ge3$ has at most $h-1\le2(h-2)$ light incidences. We may replace $3H_0$ by $2H_0$ in the marked count. All marked doubles must be assigned to that particular heavy pivot. This refinement is used in the row calculation, keeping the original bound in the following separate test.

Write $b_i$ for the actual number of such doubles at heavy $i$ and $F_H=\sum_{\rm heavy} f_i$. Then $b_i\le f_i$, $\sum b_i\ge Z$ and $b_i\ge 2f_i-F_H-H_0$, since at most $H_0$ visitors have larger supports. Minimize $\sum b_i v_i$ subject to these bounds by taking the forced amounts and filling the remaining requirement in increasing order of $v_i$.

To see why this sum matters, consider such a double $y$ at heavy $i$ and light $b$. Each of the at least $W_*$ missed members $z$ of $C_b$ gives a replacement of the two pivots by $y,z$. Hence $e_y+e_z-v_b\ge v_i$. Averaging and summing gives

$$ W_*\sum b_i v_i\le E'\max(W_*,\max_{\rm light} f_b). $$

### A separate charge for all doubles

For a double $y$ assigned to $i$, let $b$ be its other support, $p\le u$ the misses at $i,b$, and $B_b$ the total excess above $v_b$ on $C_b$. We can charge

$$ e_y+B_b/f_b $$

to this double. The sum of these charges over all doubles is at most $E'$ because at most $f_b$ charges use $B_b$. We have $e_y\ge e_0=\max(0,w-d_i-d_b-a-p-u)$ by counting contacts. Every missed $z\in C_b$ gives $e_z-v_b\ge v_i-e_y$ by the two-pivot replacement above, and also $e_z-v_b\ge w-d_b+\gamma-2a-v_b-u-e_y$ by the common neighbors in $C_b$. Summing over the $u$ missed members shows that our charge is at least

$$ e_0+\min(1,u/f_b)\max(0,v_i-e_0,w-d_b+\gamma-2a-v_b-u-e_0). $$

Indeed this expression with $e_y$ in place of $e_0$ is a lower bound nondecreasing in $e_y$. If $u=0$ the second term vanishes. For each row take the least such bound over possible partners and miss counts, rounding down to hundredths. The maximum number of doubles assigned to the row is at most $f_i$ and is further limited by the first missing-pair inequality below with the common upper bound on their miss counts. Buy at least $\max(0,m-H_0)$ slots at minimum cost. This gives a separate necessary test against $E'$, with no reuse of any charges from the other tests.

### The row calculation

For each row consider $c\le f_i$ assigned visitors with prescribed support sizes and marked count. Sort their upper miss bounds as $p_1\le\cdots\le p_c$, and write $C$ for the cost in that row, namely the visitor excesses plus the excesses above $v_i$ in $C_i$. For each $d+1\le t\le c$ take the first $t$ visitors and $C_i$. Their union contains at least $R=\max(W_*,w(t-d-1))$ missing pairs. Thus

$$ R\le\sum_{b\le t}p_b+B(t)-T(t,j). $$

The first $d+1$ already create a missing pair. If one misses a row member use that pair, otherwise use a missing pair of visitors, both complete to $C_i$. The common-neighbor bound gives $C\ge L_i-p_{d+1}-v_i$.

On the missing graph of the union assign weights $e_y-v_i$ for row members and $e_y+p_b$ for visitor $b$. Each missing pair has combined weight at least $L_i-v_i$ by counting common neighbors in $C_i$. Its cover number is at least $t-d$ by the clique bound. The threshold-counting part of the [cover estimate](packing.md) therefore gives

$$ C\ge \left\lceil(t-d+1)(L_i-v_i)/2\right\rceil-\sum_{b\le t}p_b. $$

Finally there are at least $\max(0,R-\sum_{b\le t}p_b)$ missing pairs among the visitors. Take this many cheapest numbers $\max(0,L_i-p_b-p_{b'})$ for $1\le b<b'\le t$. Their sum is at most $(t-1)C$, since the two excesses must pay at least this cost at a missing pair.

## 5. Stronger tests on a row

Here $j$ is the current independence bound and $x=n-jr$ is either zero or one. We can repeat the estimate of $q$ with the improved lower bound $2e(J)\ge n(s-1)+q\lambda$ and iterate until $q$ stops improving or is impossible. The following refinements run only on profiles surviving Section 4.

### Miss counts for several visitors at once

Write $D=d_i d_b$. For a visitor outside rows $i,b$ missing $p,u$ of their members, the cut between the two rows has size at most $D+\min(w,p+u)$ by (1) applied first without and then with the visitor. Thus for a visitor of support three with misses $p\le t\le u$, apply the union bound on the three missed lists using these three improved cut bounds. In particular, if the two largest other deficits are $b\le c$, then

$$ ptu\le u\min(w,p+t)+t\min(w,p+u)+p\min(w,t+u)+d_i(cu+bt)+bcp. $$

Indeed taking those two deficits can only increase the bound, and the larger multiplier $u$ can be paired with the larger deficit. The inequality is trivial when $p=0$. As in Section 4 also require $2w-d_i-b-c-p-t-u\le a+U$. This bounds the maximum $p$ and, from the largest possible $p+t+u$, gives a lower bound on the excess of a triple. When $W_*\ge3$ a light row with $c'$ assigned visitors of total support surplus $h$ has at least $2c'-h$ triples, since doubles cannot be assigned there.

For a collection of $t$ doubles supported on the same two rows and missing $p_\ell,u_\ell$ members, put $g=e(C_i,C_b)$. By (1) on the two cliques and those doubles,

$$ (t-1)w\le D+B(t)+\sum_{\ell=1}^t(p_\ell+u_\ell)-g. $$

If all miss counts are at least $b\ge t$, we have $g\ge p_\ell u_\ell$ for every $\ell$, so

$$ (t-1)w\le D+B(t)+2tb-b^2. $$

Here $p+u-pu/t$ is nonincreasing in both variables on $p,u\ge b$. This bounds the $t$-th largest minimum miss count at that pair of rows. For each possible partner we compute the ranked bounds, keeping them nonincreasing. Use the largest available bounds in their combined list for the unmarked doubles assigned to this row. Positions with upper bound one are always available in unlimited supply as a relaxation. This handles, in particular, unmarked doubles with a light partner when $W_*\ge3$.

### Two ways to account for the excess

When $W_*\ge3$, fix the number $c_L$ of visitors assigned to light rows. They all have support size at least three. A visitor of support size $h\ge3$ gives at most $h-1$ light incidences, plus one if assigned to a light row. Thus these visitors give at most $2H_0+c_L$ light incidences in all.

The first calculation uses the actual excesses. It can mark any

$$ Z=\max(0,\sum_{\rm light} f_b-2H_0-c_L) $$

light–heavy doubles. In this calculation mark all of them, allowing the actual total to range from $Z$ to the number of light incidences. At heavy row $i$ at least $Z-m+f_i$ of them are assigned to $i$, since all other marked doubles avoid that pivot. When $W_*<3$ use zero marks and do not restrict $c_L$.

Run a second calculation when $W_*\ge3$. At light $b$ select at most $W_*$ of its light–heavy doubles, taking as many as possible. This allows at least

$$ Z=\max(0,\sum_{\rm light}\min(W_*,f_b)-2H_0-c_L) $$

marks. For a marked double assigned to $i$, replace its charge $e_y$ by $\hat e_y=\max(e_y,v_i)$. The increase is at most the average excess above $v_b$ on its missed list of at least $W_*$ light members, by the pivot replacement argument. Since at most $W_*$ selected doubles use that light row, the increases are paid in full by the above-baseline charges on its members. **Do not count these members' charges again.** In this calculation we keep only the triple lower bound on visitor excesses at light rows. All charges at heavy rows are retained with the new values. The two calculations are independent necessary conditions.

### Matching bounds on missing pairs

Consider all the doubles assigned to $i$. A missing pair among them has one or two other pivot indices in its combined supports. For one other index $b$, every member of $C_b$ sees at least one endpoint of the pair, or we could use this member and the endpoints together with the untouched pivots. For two other indices $b,c$, the members of $C_b$ and $C_c$ avoiding both endpoints must be completely joined across the two sets, for the same reason. The product of their sizes is at most $w+d_b d_c$. Thus we can assign every missing pair to an index $b\ne i$ such that the two endpoints send at least

$$ L'_b=w-d_b-\left\lfloor\sqrt{w+d_b\max_{c\ne i} d_c}\right\rfloor $$

edges to $C_b$. When only one partner index is available we can omit the square-root term. The same assignment works for missing pairs between doubles and $C_i$, using the double's other support.

In the graph of missing pairs assigned to $b$, a matching of size $t$ gives by (1) on $C_b$ and its $2t$ endpoints

$$ t L'_b\le w(1+d_b)-2td_b+B(2t). $$

This must also hold for every smaller matching size. For a graph on $n'$ vertices with matching number at most $h$ use the edge bound $B(n')$ when $2h\ge n'$, and otherwise

$$ \max\big\{ B(2h+1), B(n')-B(n'-h) \big\}. $$

This follows from the same Tutte–Berge calculation as in Section 3, taking the maximum of the convex expression there at $i=0,h$. Bound the missing pairs among doubles both by summing these edge bounds over partners and by using the sum of the matching bounds for the whole missing graph.

If $z$ of the doubles are marked, the argument restricted to them uses only light partners. They each miss at most one member of $C_i$. When $2(w-\lfloor\sqrt w\rfloor)>w+6$, each light partner graph on the marked doubles **and** $C_i$ has matching number at most one. It is a star, a triangle or empty. If $\ell$ is the number of available light partners, the number of missing pairs within this union is at most

$$ \max_{0\le t\le\min(z,\ell)}
\left[B(z+1)-B(z+1-t)+3(\ell-t)\right]. $$

To see this, remove all distinct star centers among the marked visitors, costing at most $z,z-1,\ldots$ edges in succession. All centers in $C_i$ together cost at most the number of marked visitors still present, which if positive uses just one more term of that progression. The remaining triangles cost at most three each. Take the minimum with $z$ plus the earlier bound among just the marked visitors.

Use these upper bounds with (1) and $W_*$ on $C_i$ plus either all assigned doubles or just the marked ones, whenever the union has at least $r$ points. For the full set, the unmarked doubles contribute at most their ranked miss bounds and the pairs involving them. In the first calculation at $W_*\ge3$ all unmarked doubles at a heavy row have only heavy supports. An independent subset has size at most the number of heavy rows, since the light pivots can be appended. Hence the unmarked doubles already span the corresponding Turán minimum in edges. If there is no other heavy row such a double is impossible.

### Prefix tests

In a row of size $s_i=w-d_i$ with pivot excess $v=v_i$, put $L=L_i$. Consider a prefix of $t\ge d_i+1$ visitors, marked doubles first, the others sorted by increasing individual upper miss bounds. Let $p_\ell$ be the bounds and $m'$ the total *actual* misses of these visitors in $C_i$. Let $R=\max(W_*,w(t-d_i-1))$, $b$ the total above-baseline excess of the original row members and $S$ the sum of the visitor charges. A charge is the actual excess unless increased as above.

Enumerate $m'$ between $\max(0,R-B(t)+T(t,j))$ and $\sum p_\ell$. For a visitor with $p>0$ actual misses each missed member has at least $L-v-p-\hat e_y$ above baseline. Hence $\hat e_y\ge L-v-p-\lfloor b/p\rfloor$. The minimum $S$ from these bounds and marked charges, with specified $b,m'$, is computed by adding one visitor at a time and trying $0\le p\le p_\ell$. If $p=0$ use just the marked or nonnegative lower bound.

There are at least $M=\max(0,R-m')$ missing visitor pairs. If positive this gives

$$ S\ge LM/(t-1)-m',\qquad S\ge L-\min(m',p_{(1)}+p_{(2)}) $$

by summing the pair inequalities or using one pair, where $p_{(1)},p_{(2)}$ are the two largest bounds. The cover inequality in Section 4 gives $S+b\ge (t-d_i+1)(L-v)/2-m'$.

**Independent subsets of the visitors.** For any nonempty independent set $X$ in the prefix, $|N_J[X]|\ge r|X|+x$ by $N_{j-|X|}$. At most $s_i$ of this neighborhood is inside $C_i$. An individual visitor with $p$ actual misses has at most $r+a+\hat e_y-s_i+p$ vertices of its closed neighborhood outside $C_i$. Therefore

$$ \sum_{y\in X}(s_i-a-\hat e_y-p)\le s_i-x. \tag{3} $$

There are at most $E_0=B(t)-M$ edges among the visitors. The graph is colorable in $c=\lfloor(1+\sqrt{1+8E_0})/2\rfloor$ colors, since a vertex-minimal graph requiring $c+1$ colors has minimum degree at least $c$ and at least $c+1$ vertices. Sum (3) over its independent color classes to obtain $S\ge(t-c)s_i-ta+cx-m'$.

For a second estimate put $\theta_y=\max(0,s_i-a-\hat e_y-p)$ and $D=s_i-x$. When $D>0$, (3) shows that every independent set has total weight at most $D$ by using only the positive terms. Writing $d_y$ for degree within the prefix, choose a random permutation and keep vertices preceding all their neighbors. These form an independent set, so $\sum_y\theta_y/(1+d_y)\le D$. By Cauchy–Schwarz, $Y=\sum_y\theta_y$ satisfies

$$ Y^2\le D(Y+\sum_y d_y\theta_y). $$

Every actual miss count is at least $l=\max(0,\min p_\ell+m'-\sum p_\ell)$, so $\theta_y\le A=\max(0,s_i-a-l)$. In the second calculation a marked visitor has $\theta_y\le A-\min(A,v)$. Thus with $z$ marked visitors in that calculation (use zero in the first),

$$ \sum_y d_y\theta_y\le 2AE_0-\min(A,v)\max(0,E_0-B(t-z)). $$

This increasing function of the edge bound counts at least one discounted endpoint for each edge that cannot be internal to the unmarked visitors. Solving the quadratic bounds $Y$ from above and $S\ge t(s_i-a)-m'-Y$ from below.

The program minimizes the joint lower bound on $b+S$ over $b,m'$ for each prefix, taking the maximum over prefixes. Truncation at $4w+1$ is safe since larger $b$ alone would already cost that much. Taking the maximum with the earlier row bound gives a necessary cost. The aggregation across rows uses the same visitor, surplus and mark totals as before.

## 6. Reproduction

Run **python -B verify.py** with Python 3.11 or later. The program uses only integer arithmetic. It enumerates sorted deficits and pivot weights (sorted within equal deficits), and for each row enumerates the counts, support sizes and marked visitors above. A dynamic program adds rows, retaining the least cost for each triple of total visitor count, support surplus and marked count. Only a state $(m,H_0,Z)$ of cost at most $E'$ could survive. Every omitted restriction relaxes the test. The program raises an exception if a necessary state survives.

For $12\le r\le19$ the auxiliary checks exclude $n=3r$ at $j=3$ and give the following additional edge floors. A dash means no additional claim is used.

| $r$ | $F(4,4r)$ | $F(5,5r)$ | $F(6,6r)$ | $F(7,7r)$ |
|---:|---:|---:|---:|---:|
| 12 | 312 | — | — | — |
| 13 | 364 | 446 | — | — |
| 14 | 420 | 522 | — | — |
| 15 | 486 | 603 | 710 | — |
| 16 | 557 | 691 | 812 | 934 |
| 17 | 634 | 785 | 923 | 1061 |
| 18 | 716 | 885 | 1040 | 1193 |

At $r=18$ the program also checks $F(8,8r)\ge1346$. For $r=19$ the row for $F(4,4r)$ through $F(8,8r)$ is $799,991,1162,1334,1505$. See [the additional tests](nineteen.md) for the full calculation including the slot and matching bounds. These refinements are valid also at earlier orders where enabled.

All other lower bounds follow from the deletion recursion. The code tests each auxiliary bound before using it. For $3\le r\le10$ deletion alone suffices. For the remaining orders the reported row tests exclude the surviving choices of minimum degree, for both the auxiliary bounds and (2). This leaves no possible minimal $k$ in the stated range.

The verification is a finite calculation based on the written argument. It checks neither the graph lemmas themselves nor the unbounded family of parameters.
