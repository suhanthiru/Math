# Bounded branching in any denominator

A binary tight hierarchy can be drawn as a tree with the original vertices at the leaves, all internal vertices of degree three, and each tree edge inducing an $x$-tight cut. At an internal vertex the three parts have pairwise link weights one. We call each of the three sets of links a bundle. A triangle refers to these three parts and bundles, not to a triangle of the original support. Delete the singleton leaves to obtain the tree of triangles. Call its vertices of degree three branch vertices. Choose a central triangle. Suppose **each component after removing the central triangle contains at most one branch vertex**. The path between two branch vertices may be arbitrarily long. There is no bound on $n$ or the denominator.

Under these hypotheses $4x/3$ dominates a distribution of spanning connected even multigraphs using every unit edge in every outcome. In particular any binary hierarchy with at most three branch vertices suffices. Take a middle branch vertex in the tree obtained by suppressing two-valent vertices, or any suitable center if there are fewer than two branch vertices. With four branch vertices it suffices that their reduced tree is a star. Also, if $x$ has at most five unit edges and has a binary hierarchy, this theorem applies. Indeed every degree-one vertex in the triangle tree has two singleton neighbors in the original tree, hence exhibits a distinct unit edge. The number of such vertices is two more than the number of branch vertices whenever the triangle tree has at least two vertices.

## The boundary test

At a noncentral triangle, write $L,R$ for the two exterior bundles meeting its parent part and $K$ for the new bundle between the two child parts. All three have total weight one. An input distribution has already assigned exterior multiplicities, with each edge within its $4x_e/3$ mean budget. The parity of the two exterior totals agrees. Call this common bit $T$. A basic input satisfies $\Pr(T=1)\ge2/3$. A strong input further satisfies
\[
    \Pr(\text{odd total multiplicity in }S)\le2/3
    \quad\text{for every subset }S\subseteq L\cup R .
\]
In particular the first inequality is an equality for a strong input. We will keep all new bundles nonempty and use $K$ with parity $T$. This preserves all incident parities at the contracted parts and connects the new parts. Gluing therefore gives connected spanning even multigraphs as in the third-integral rule. An original unit edge accounts for the entire bundle when it first receives multiplicity, so is present.

If both children are singletons, use a single link for odd $T$ and a double otherwise, selecting it proportionally to $x$ within $K$. Its expected total is $2-\Pr(T=1)\le4/3$.

## Chains cost no additional invariant

Suppose just one child is nonsingleton. Its exterior bundles at the next triangle repartition $L\cup K$ into $L_0\cup K_0,L_1\cup K_1$ of unit weight each (interchange $L,R$ first if needed). We have $x(K_i)=x(L_{1-i})$. Use a single member of $K_i$ if and only if $L_{1-i}$ has odd multiplicity. Select it in proportion to $x$ within that group, independently of the exterior pattern. This uses at most $4x_e/3$ in expectation on each edge. When no group is used, put a double somewhere in $K$. The remaining capacities pay for this since the total expected multiplicity including those doubles is $2-\Pr(T=1)\le4/3$. A group of zero weight is never required.

The parity of each of $L_0\cup K_0,L_1\cup K_1$ is now $T$, so a basic input produces a basic input. Moreover a strong input produces a strong one. Preselect representatives independently of all previous outcomes before applying the rule. For each choice of representatives the output parity of an arbitrary subset is a binary linear function of the old parity bits, hence the parity of a fixed subset of the previous exterior. Doubles contribute nothing. Average over the choices.

## One branch vertex

Both sides now open to new triangles. Group the parts of $L$ and of $R$ according to their destinations in those triangles. Use the notation of weighted-strip.md with two columns. The bundle $K$ supplies a $2\times2$ matrix $A$ of total one. Its row and column sums match the respective exterior group weights in opposite physical order. Write the incoming bits as $(t,i,j)$ with $t=1-T$. In addition to the five inequalities of the two-column calculation, strong input gives
\[
    3\Pr(i\ne j)\le2,\qquad
    3\Pr(i\ne j\mathbin{\rm xor} T)\le2.
\]
These concern the union of the left group 1 with each of the two right groups. For this smaller domain there is a two-column certificate in which **both** rungs are always positive. Its vertex count, also 134, is independently obtained from signed minors of a matrix with eight rows and 19 columns. See cert/branch.jsonl and src/check_strip.py. These are different tables from cert/strip2.jsonl.

Only assign the central links from these tables, choosing any required original edge in its matrix cell proportionally to capacity. The two rungs of the local certificate are placeholders for the two future child bundles. The parity on each future bundle is determined by the already assigned edges at one vertex of its column. A rung that always occurs and has mean at most $4/3$ is odd with probability at least $2/3$ because its values are one and two. Thus each child receives a basic input, which suffices for any remaining chain. The central step is present in every row by connectivity of the four-vertex witness and has the required parity at both ends. These statements imply the gluing conditions without requiring any particular distribution of individual labels inside the child bundles.

## Initialization

Number the three corners cyclically. At corner $j$ partition the two incident bundles according to the two parts of the adjacent triangle. At a leaf use the original two bundles as the two groups. Give one group value 0 and the other 1. Orient the bundle cycle and, at each corner, reverse the two bit names on the incoming bundle only. Now for each bit the weight entering that bit at a corner equals the weight leaving it. Indeed each of the two unreversed groups had weight one and each bundle has weight one.

The cell weights are thus a circulation on three layers with two states each and arcs from one layer to the next cyclically. Decompose into directed simple cycles. Each has length three or six. Normalize each to total weight one on each layer, making the decomposition convex. In a selected cycle use two labels of weight one half per bundle, duplicating an arc if the cycle has length three. At each corner the prescribed groups, in the original bit names, have two labels each. Assign an actual link to each arc occurrence independently of later choices, selecting in proportion to weight in its cell.

The two-label single-exchange law now initializes all three corners. For precision, each bundle has two labels, one distinguished at each end. Choose the marks to realize the prescribed repartition by exchanging them if it differs from the original, choosing them freely otherwise. Its corner law in 18 rows has singleton/singleton table
\[
 \begin{pmatrix}4&2\\2&4\end{pmatrix},
\]
two rows each for the first pair alone, the second pair alone, and neither. It is invariant under the exchange. Every label has load twelve after filling empty bundles with doubles. All subset odd probabilities are at most $2/3$. Singletons and their complements have mass $8/18$, while pairs have mass $8/18$ or $12/18$. The prescribed groups have odd mass $12/18$. Thus every child has strong input, even after mapping to the actual links, since each subset pulls back to a subset of the four labels. Expected loads on physical edges are at most $4x/3$ by averaging over cycles and label choices. This proves initialization and the theorem.

The procedure is constructive. There is no need to retain support exponential in the length of a chain. For example, on the way from the center to the only branch vertex below it, each output parity bit is a binary linear function of one of at most four central port bits per component, conditional on all independent choices of representative labels. For a deterministic polynomial-time rounding at given costs one may also derandomize the chain choices by conditional expectations, as detailed separately once the required marginals have been computed. The existence argument itself uses only finite support.
