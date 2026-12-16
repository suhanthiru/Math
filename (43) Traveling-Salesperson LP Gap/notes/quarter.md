# A 36-walk rule for four labels, including two-for-two exchanges

Let $4x$ be integral with a supplied binary tight hierarchy. Place four labels in each bundle. At an edge of the tree of internal triangles, compare the two partitions of the eight ports into two groups of four. Choose the orientation that makes their overlap at least two. Define the distance as four minus the overlap. It is zero, one or two. Suppose the edges of distance one form a matching in the triangle tree. There is no limit on the number or adjacency of edges of distance two. A law of **36** connected spanning even multigraphs has total load $48x$. This statement also works when there are parallel copies among the labels.

Choose a perfect matching of the four labels in each bundle. Impose these rules.

* At a distance-two corner require both pairs of each bundle to cross the two-by-two partition induced by the opposite triangle.
* At distance zero or one, carry the bundle matching over by the evident bijection to the corresponding bundle across this interface (replace the departing label by the entering label, if any).

Such choices always exist. Follow a bundle through corners of distance at most one. The components are paths, possibly of length zero, since every bundle has two ends and no nonbacktracking closed walk exists in a tree. Pull back the constraints to one four-element set per path. At most two matchings are forbidden among the three.

Of the 36 local rows, use 12 even rows. Choose one of the six pairs of the three matchings, twice each. Use its two labels as singles, and in each inactive bundle independently schedule a double, twice per label over its eight inactive rows. Only the pair is visible to parity. A corner therefore sees each of its four pairs twice, and sees the empty mask four times.

Use a singleton in each bundle in the 24 odd rows. Specify their joint distribution two bundles at a time. In the following instructions each matrix entry denotes twice that many rows. Rows and columns correspond to the four labels in their respective bundles. All row and column sums are three.

1. At a leaf or distance zero take $J-P$ for any permutation matrix $P$ and all-ones $J$. Use the same matrix on both sides of a distance-zero interface.
2. At distance one put the exchanged label first, its mate second, and the remaining two last on each bundle. Use
   $$
   D=\begin{pmatrix}2&1&0&0\\1&0&1&1\\0&1&1&1\\0&1&1&1\end{pmatrix}.
   $$
   The pair law on the eight ports (including the even rows) is unchanged by swapping the two exchanged labels. Indeed a pair of an exchanged label and its mate trades with one matrix entry of weight one, and the unmarked pair in a matching is unchanged.
3. At distance two, call the four cell sets $A,B,C,D'$ where the current groups are $A\cup B,C\cup D'$ and the opposite groups are $A\cup C,B\cup D'$. Every two-label mask across $A,D'$ or $B,C$ is assigned entry one. Across $A,C$ and $B,D'$ use entry one exactly on the matching pairs chosen by the opposite triangle. This gives $J-P$, since each label has two neighbors in the opposite diagonal cell and one in a matched cell. The two diagonal blocks are unchanged across the interface, while the other odd-mode entries correspond exactly to the opposite even pairs.

In a triangle at most one matrix is of type $D$. There is a simultaneous integer table of 24 triples giving the three stated projections. To see that a tiny finite verification suffices, name the bundles $X,Y,Z$ with $D$ on $XY$ if present. Relabel so that $XY$ is $D$ or $J-I$ and $YZ$ is $J-I$. The matrix on $XZ$ is $J-P$ for one of the 24 permutations. For these 48 cases direct tables are in cert/quarter.json, with their projections checked by src/quarter.py. The extra factor two is useful for the transposition when all three matrices have the latter type.

Each label appears six times in odd rows, twice in selected even pairs and twice as a double, total load twelve. The 36-row extensions glue by bijections of identical parity masks. All new bundles are nonempty and every vertex has even degree. Thus the resulting rows are spanning and connected. The mass is $12\cdot4x=48x$ as required. The path matching and table selections are deterministic and polynomial. This does not require guessing a particular feasible global matching of the original support.

The supplied hierarchy matters to the stated sufficient condition. Counting successes in a particular greedy hierarchy is only a lower bound on the number of points admitting such a hierarchy. The two local rules for one and two exchanged labels above have not been shown to cover triangles incident with two distance-one edges.
