# A finite reduction for arbitrary exteriors

Work with a feasible support vector $x$, with no integrality assumption. Suppose it contains $d=h+1\ge3$ disjoint pairs of vertices, called columns, each joined internally by a unit edge (the rung). For each of the $h$ consecutive steps there are two half edges forming a perfect matching between consecutive columns. All other edges at these vertices must be external at the first or last column, by degree. We assume the remaining vertices are nonempty and no edge outside the listed structure joins two strip vertices. Each terminal track thus has total external weight $1/2$. More generally the links at any step may have any nonnegative $2\times2$ weight matrix with row and column sums $1/2$. The rungs may be disjoint subdivided unit paths. No assumption is imposed on the remaining graph.

**Reduction.** Suppress rung subdivisions, contract each rung, and combine parallel weights. This gives a smaller feasible instance $\bar x$ with a unit path of length $h$. If $\tfrac43\bar x$ dominates a distribution of connected spanning even multigraphs then so does $\tfrac43x$. All rungs are used in every lifted outcome. There is also a mandatory version. If the reduced distribution uses all unit edges in every outcome, all original unit edges can be required in every lifted outcome.

For feasibility use the subdivision lemma and lift any cut under the contractions. A rung contraction preserves weighted degree two. For the converse a split is feasible by the two rounded cuts argument of split-envelope.md. First consider two parallel tracks, relabelling the vertices in each pair as necessary. If parallel edges were combined in the exterior, reassign copies individually by their fractional shares. This respects every edge budget. An original exterior unit edge is the sole member of its bundle.

Reduce positive multiplicities to one or two without changing parity. The path can be single throughout, double throughout or doubled apart from one gap. Two gaps would isolate vertices. Let the corresponding probabilities be $p,t,g$ with sum one. Redistribute the gap uniformly and independently of the exterior conditional on the broken case. This preserves connectivity since each remaining stub hangs from a terminal, and the exterior already connects the terminals in such a row. The common load
\[
 p+2t+2(1-1/h)g=1+t+(1-2/h)g\le4/3
\]
follows by averaging over the old path. For $h=2$ and $g>2/3$, replace enough gaps by intact doubles to set $g=2/3$. The new $t=1/3-p$ is at most $1/3$, so the inequality still holds. Thus $g/h\le1/3$ for all $h\ge2$.

In a single row each terminal has external degrees of odd parity on one track and even parity on the other. Encode the track of odd parity by a bit. At a rail step use exactly one track. Inside each column use one rung if its two neighboring bits differ, and two otherwise. A terminal bit plays the role of the neighboring step beyond the end. These rules ensure even degrees at both vertices. To count the second copies, XOR the sequence of $h+2$ bits (beginning and ending with terminal bits) with the alternating string $0101\ldots$. In these coordinates the rung is doubled just when the bit changes.

Put $\alpha=1/3-g/h$ and $\beta=p/2-\alpha$. Both are nonnegative, by $g/h\le 1/3$ and the common load bound. In mass $2\alpha$ of the single rows use one common fair transformed bit on all the internal steps. Each terminal rung has extra expected load $\alpha$ and no internal rung has an extra copy. In the remaining mass $2\beta$ keep each transformed terminal bit through the adjacent step. If they differ, put the unique change at a uniform interior column. This costs at most $2\beta/(h-1)$ extra at an interior rung. At any step each actual track gets at most $\alpha+2\beta=p-1/3+g/h$ from the single rows.

In a double row a step bit is 1 if both tracks are used once and 0 if one uniformly chosen track is doubled. The terminal bit is 1 when both external degrees are odd, 0 when they are even. The same actual-bit rule for rung multiplicity works. A bit 0 step always has mean one on each track. On an intact row alternate the bits between the two terminal bits, with at most one failure of alternation at a uniform interior column. This costs at most $t/(h-1)$ extra at an interior rung.

For a broken row use bit 0 at the gap and no rail there. Each side has a segment of columns between one fixed external bit and the gap bit. For given exterior data each side needs a failed alternation in exactly one parity of its possible lengths $1,\ldots,h$. We can arrange that each column is used for at most one such failure over all $h$ gap choices. For the $j$-th shortest left segment requiring a failure put it at the $j$-th column from the left. Count separately from the right for right segments. These placements fit because a $j$-th length is at least $j$ and the two lists use at most $2\lceil h/2\rceil\le h+1$ positions in all. The extra per rung is therefore at most $g/h$. When $h=2$ each list has size one and neither uses the middle column.

Every rung has base load one. Extra terminal load is at most $\alpha+g/h=1/3$. For $h=2$ the extra middle load is at most $2\beta+t=1/3$. For $h\ge3$ the extra interior load is at most
\[
 \frac{2\beta+t}{h-1}+\frac gh
   =\frac{1/3+g/h}{h-1}\le\frac13.
\]
Each rail's mean is at most
\[
 p-1/3+g/h+t+(1-1/h)g=2/3.
\]
All columns remain connected via the rungs and projecting the lifted graph gives a connected spanning graph. The row parity tests give Eulerian walks. Subdivision of every rung is harmless. The mandatory case simply has no gaps. For a general step matrix decompose it as a convex combination of the two half matchings. Sample all step choices with the prescribed marginals, then apply the preceding argument conditional on those choices. Every particular rail is covered under a bound of $2/3$ when present and zero otherwise, giving the required load. Polynomial support is available by shared quantiles or by support reduction. No independent matching choices are required.

## Two columns with unsubdivided rungs

The finite reduction also holds at $h=1$ when the new rungs are single edges and they need not be used in every row. After reducing multiplicities in the smaller witness let $p,t,g$ be the probabilities of one, two or zero copies of the central link. Set $d=g+p/2=1-t-p/2$. The edge budget gives $d\ge1/3$. We give two local options. In either option the exterior is unchanged. The first has conditional expected loads at most $1+u$ per rung and $1-u$ per rail, with $u=1,1/2,0$ according as the central link has multiplicity $0,1,2$. The second has loads at most one on each of the four edges.

* For zero copies in the first option use no rail and the usual rung rule (one when both incident exterior parities are odd, two otherwise). The contracted endpoints were already connected through the exterior.
* For two copies in either option, and for zero copies in the second option, inspect the two terminal bits. If both are 1, double a fair rail and use both rungs once. Otherwise use both rails once and use a rung precisely in the columns with bit 0. At least one rung is present, so the four vertices are connected.
* For one copy the first option uses a fair single rail, with the ordinary rule of two rung copies on a matching end and one copy on an opposite end. For the second option, if the two exterior odd tracks agree, use the opposite rail once and both rungs once. If they differ, use an equal mixture of the first option and this variation. Choose the single rail fairly, double the other rail, omit the rung at the end matching the single rail and use the other rung once. In the variation each rung has expected load $1/2$ and each rail $3/2$. Both rails and one rung connect all four vertices. The omitted rung used to be doubled, so all parities are unchanged.

Choose the first option with probability $1/(3d)$ independently of the boundary state. Since $\mathbb E u=d$, the total expected loads are at most $4/3$ on each rung and $2/3$ on each rail. The argument for arbitrary step matrices is unchanged. This two-column rule does not assert a mandatory lift.

**Consequence.** A counterexample minimizing order cannot be supported by a point containing such a strip. Otherwise all metrics on the smaller order satisfy the bound. The support-walk duality of subdivision.md with no replacements gives the hypothesis of the reduction. For at least three columns the reduction also applies separately to the mandatory problem. In the latter problem the unit path can first be suppressed before looking for a distribution. The reduction does not assume that the reduced point is extreme.

The proof only uses the external parities, with no estimate of their distribution. A bit of odd parity in a single row can therefore be arbitrarily biased.
