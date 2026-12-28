# Consistent pair tables on every tight-cut tree

Research note, 28 December 2026.

Let $x$ be a real subtour point. Draw each positive link as its path in **any** tree with the cities as leaves, no degree-two internal vertices, and every tree cut tight. This includes trees for maximal laminar families of tight cuts. On a tree edge $f$ let $E_f$ be the set of links crossing it. The weight of a set of links is denoted by $w$. Thus $w(E_f)=2$. At an internal node $v$ the angle between directions $f,h$ carries $E_f\cap E_h$, of weight at most one by the subtour cut separating the two corresponding branches from the rest.

**Pair theorem.** There is a law separately on each tree edge, with the following properties. Use masses in units of $1/9$.

1. The edge is empty with mass one and carries an unordered pair of physical names with mass eight. Doubles are allowed. The incidence of name $i$ on every edge of its path is $8x_i$, counting copies.
2. If two tree edges both carry a given pair of names in their lists of possibilities, the assigned mass of that pair is the same on both. Equivalently, the restrictions to names shared by the two edges agree, including multiplicities and the empty restriction.
3. For every tree segment $P$ with at least two edges, let $Y$ consist of the links using the whole segment. On any edge of $P$ the mass of pairs lying entirely in $Y$ is
$$
                          g(w(Y)),\qquad g(s)=(2s-1)_+^2.
$$
The incidence of a particular $i\in Y$ in these pairs is at most $4x_i(2w(Y)-1)_+$. A distinct pair $ij$ that travels together through at least two edges has mass at most $8x_i x_j$.

There is no bound on the degrees, the number of links in an angle, the number of overlaps of the paths, or the denominators. The theorem solves the consistency constraints **between individual tree edges**. It does not supply a joint law on the incident edges at a node. In fact the displayed square prescription can preclude that joint law. We explain the obstruction and an additional connectivity test below.

## A local capacity inequality

For four nonnegative numbers in a square
$$
             \begin{pmatrix}a&b\\ c&d\end{pmatrix},
           \qquad s=a+b+c+d\le1,\qquad \rho=(s-1/2)_+,
$$
put
$$
\begin{aligned}
 \gamma={}&g(s)-g(a+b)-g(c+d)-g(a+c)-g(b+d)\\
          &\hspace{25mm}+g(a)+g(b)+g(c)+g(d),\\
 H(x,y)={}&8\min(xy,\rho x,\rho y).
\end{aligned}
$$
Then
$$
                         0\le\gamma\le H(a,d)+H(b,c).               \tag{1}
$$

For the lower bound put the largest row and column through $a$. Only these lines can have mass above $1/2$ and only $a$ can be a cell above $1/2$. Increasing the largest column to $s$ adds at least as much as increasing $a$ to the largest row, from a starting point at least as large. Convexity and monotonicity give the claim.

The upper bound is immediate for $s\le1/2$. If a cell is at least $\rho$, put it at $d$. Every subset of the other three cells has mass at most $1/2$. For $\phi(t)=t_+^2$ we have
$$
   \gamma/4=\rho^2-\phi(\rho-a-b)-\phi(\rho-a-c)+\phi(\rho-a-b-c).
$$
The first part $\rho^2-\phi(\rho-a)$ is at most $2\min(ad,\rho a,\rho d)$ since $d\ge\rho$. The remaining second difference is at most $2bc$ by integrating $0\le\phi''\le2$ over a rectangle. It is also at most $2\rho b$ and $2\rho c$ by using just one first difference. This proves (1) in this case.

If every cell is at most $\rho$, put
$$
 u=a+b-s/2,\quad v=a+c-s/2,\quad z=a+d-s/2,\quad \epsilon=(1-s)/2 .
$$
Then
$$
\begin{aligned}
 \gamma/4&=\rho^2-(|u|-\epsilon)_+^2-(|v|-\epsilon)_+^2,\\
 2(ad+bc)&=s^2/4+z^2-u^2-v^2 .
\end{aligned}
$$
Here $|u|+|v|=\max(|a-d|,|b-c|)\le\rho$. Apply $t^2-(|t|-\epsilon)_+^2\le2\epsilon|t|$ twice, and use $s/2=\rho+\epsilon$. This gives $\gamma/4\le2(ad+bc)$ as required.

## Pairs within an angle

Choose once for each internal node and incoming direction a binary hierarchy of the other directions. Isolate one direction of largest angle weight at the first split, with arbitrary further splits. Use the same hierarchy on all later restrictions, suppressing empty parts and redundant levels. For a group $X$ of links using an angle, follow its paths outward on both sides. This gives two nested families of subsets of $X$, one on each side. At each branching use the chosen hierarchy for the incoming direction. Stop that side at a leaf, even if several names have that endpoint. Each family includes $X$.

Consider every nonempty $Y$ obtained by intersecting a cluster on each side. Call $Y$ a bundle for this calculation. Inside $Y$ use the two restricted hierarchies. We prescribe mass $g(w(Y))$ of pairs contained in $Y$ and prove an incidence bound by induction in order of increasing size.

For a singleton give its double the prescribed mass. For a larger bundle take the first nontrivial split on each side. If only one side splits, use that split twice. At least one splits because the physical links have distinct endpoint pairs. Write $a,b,c,d$ for the four intersection masses. The rows, columns and cells that are nonempty are smaller bundles. Pairs in any row or column already have their masses, with pairs within a cell counted on both lists. Inclusion-exclusion leaves $\gamma$ to assign on opposite cells. Indeed every proper sub-bundle lies in a row or a column, by nesting on each side. Equivalently a pair is first assigned at the intersection of the smallest clusters on the two sides containing both names.

Distribute $\gamma$ to the two opposite blocks in proportion to the capacities in (1), giving nothing when both capacities vanish. Within a block use the product of the two normalized weight distributions. This is invariant under row, column or side reversal and uses only the restricted hierarchies. It gives each distinct pair $ij$ at most $8x_i x_j$.

For a name $i$ in the cell of mass $a$ we claim its incidence inside $Y$ is at most $8\rho x_i$. The singleton case follows from $2g(x_i)\le8x_i(x_i-1/2)_+$. If a line containing $i$ has mass $t\ge1/2$, its old incidence is at most $8(t-1/2)x_i$ by induction. All partners outside that line together add at most $8(s-t)x_i$ by the distinct-pair bound. Otherwise neither line contributes anything and the block containing $i$ receives at most $8\rho a$, divided proportionally on this cell. This proves the bound. Its coefficient four in the theorem is sharp for this prescription. In a group of weights $t,1-t$ with $t$ small the lighter incidence is $1-g(1-t)=4t-4t^2$.

The calculation agrees over a shared segment. In any one of its angles the links using the segment are the intersection of the two clusters imposed by the two continuations of the segment. Upon restriction the two hierarchies are precisely those obtained by looking beyond its ends. All intermediate steps along the segment have just one nonempty continuation. Hence these links and each of their sub-bundles get the same internal pair assignments whichever angle is used. This argument also handles a segment ending at a leaf. At an angle with just one physical link its weight may be less than one.

## Completing a tree edge

Partition $E_f$ by the next direction at each end of $f$. Call the two partitions rows and columns. At a leaf duplicate the other partition. Each line has weight at most one, and each partition sums to two. All pairs in a row or a column have just been fixed. Write $A,B,C$ for the sums of $g$ of the row, column and cell weights respectively. The mass already assigned is $A+B-C$. The remaining mass is $T=8-A-B+C$.

At each name the remaining incidence $u_i$ is nonnegative, since each of the two angle calculations consumes at most $4x_i$ there. We need pairs of names differing in both row and column, with incidences $u_i$. It suffices to show every line has remaining incidence at most $T$. In fact $\sum_i u_i=2T$. Normalize by $T$ and view each label as a link between its row and column. These values are a fractional matching of size two in a bipartite graph, with parallel links allowed. Splitting one unit of capacity at each row and each column and sending two units of flow gives the usual integral network polytope. A convex decomposition into integral flows gives the required distribution on pairs. Here $T>0$ since $g(t)\le t$ on $[0,1]$.

For a row of weight $t$, let $D$ be the mass already assigned wholly **outside** this row. Its remaining incidence is at most $T$ exactly when
$$
                       D\le8(1-t)+g(t).                            \tag{2}
$$
Indeed the fixed mass inside the row is $g(t)$ and the straddling pairs count once toward its required incidence $8t$. For $t\le1/2$, (2) follows from $A+B\le4$. For a heavier row put $\delta=1-t$. The right side of (2) is $(1+2\delta)^2$.

**The isolated largest row.** Suppose this is the row isolated in the initial binary split at that end of $f$. Within each column the complement of this row is a cluster, so it got exactly the mass $g$ of its weight. This is also true with a duplicated partition. On the matrix of cells outside the row, $D$ is therefore the sum of $g$ on its rows and columns less the sum on its cells. For any nonnegative matrix this is at most $g$ on its whole mass, here $g(1+\delta)=(1+2\delta)^2$.

To see the matrix inequality, note that
$$
    g(x+y)-g(x)-g(y)=\int_0^x\int_0^y 8\,{\bf1}_{a+b>1/2}\,db\,da .
$$
The difference is superadditive in the pair $(x,y)$ under coordinatewise addition. The two small rectangles fit disjointly up to boundaries in the larger one by translating the second to the opposite corner, which can only increase its integral. Thus merging two rows increases $g$ of their row totals by at least the increase in the sum on their cells. Merge down to one row.

**Another heavy row.** Write $1-\eta$ for the largest weight, with $0\le\eta\le\delta$. If the other rows apart from these two all have weights at most a half, they contain no fixed pairs internally and have total weight $\delta+\eta$. Fixed pairs outside the specified row either lie in the largest row or use one of those other names in a column pair. Hence
$$
          D\le g(1-\eta)+4(\delta+\eta)
           =1+4\delta+4\eta^2\le(1+2\delta)^2 .
$$
The factor four uses the incidence bound in each column. If there is a third heavy row then $\delta+\eta>1/2$, so $\delta>1/4$. At most two heavy rows lie outside the specified one, and their excesses over a half sum to at most $\delta$. Their $g$-sum is at most $4\delta^2$. All column pairs together have mass at most two. Thus $D\le4\delta^2+2\le(1+2\delta)^2$. This proves (2). The column proof is identical.

Only pairs of links sharing just $f$ can be added at this stage. Add empty mass one. On common names the internal pair assignments and individual incidences determine the restricted laws, proving all edge assertions.

## What still has to be coordinated

At a trivalent node the three angles have weight one. The theorem gives each angle mass one of inactive pairs, active mass six across the groups at each direction, and the correct one-name margins. This is all of the [partial-cycle conditions](local-angles.md) except existence of the simultaneous active triples. In particular, completing any two of the three active tables jointly is automatic by conditioning on their shared index.

The third table is essential. On the [15-city trivalent extreme](terminal-pivots.md#one-extreme-point) the formula gives $g(2/3)=1/9$ for every pivot omission, including the specified interior one. The necessary inequality there would give $1/9\ge 2/3-2/9$, which is false. This holds for **any** choices in the pair theorem with the stated bundle totals. The extreme itself has a four-thirds law.

At higher degree a joint state at a node would specify a multiset of labelled links joining its directions, with degree zero or two at each direction. The pairs seen on its directions must be the prescribed edge laws. If achieved on every node, the usual tree conditioning glues these states and gives a global even multigraph of mean $8x/9$. Connectivity still requires work.

## Exact checks

The [checker](check_quadratic_pairs.py) tests (1) on all 91,390 nonnegative integer cell tuples with sum at most 36, using denominator 36. It constructs the angle assignments independently, checks their agreement on overlaps, and decomposes the fractional matchings exactly on 52 rational trees, including contractions to maximum internal degree 11. There are 18,617 bundle occurrences and the largest angle has 26 distinct links. For the 15-city extreme it also exhibits a violation of the elementary active inequality
$$
              K_{AB}(i,j)\le\sum_k\min(K_{AC}(i,k),K_{BC}(j,k)).
$$
The universal assertions follow from the inequalities above. The finite checks test their implementation.
