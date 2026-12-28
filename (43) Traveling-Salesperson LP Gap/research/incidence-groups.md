# Nested incidence groups at every city

Let $x$ be a real subtour point. At each city prescribe a laminar family of sets of its incident links. At one city two sets must be disjoint or one must contain the other. Families at different cities are independent choices. For a group $A$ let $p_A$ denote the probability that its total multiplicity in a random walk is odd.

**Conditional reduction.** Suppose every expanded subtour point has a distribution over connected spanning even multigraphs with expected edge counts at most $4x_e/3$ and probability $2/3$ of odd multiplicity on every weight-one edge. Then for every point and every such prescription the following holds. There is a walk law with counts in $\{0,1,2\}$, exact means $4x_e/3$, each double probability at most $1/3$, and
$$
                |p_A-2/3|\le \tfrac43|1-x(A)|                    \tag{1}
$$
at all the prescribed groups simultaneously.

In particular, every prescribed mass-one group can require odd probability exactly $2/3$. Each city may specify an arbitrary linear order of its incidences and apply (1) to **every prefix**. This is a joint assertion. A proof of (1) with the walk law depending on just one group would not imply it.

## Fractional trees as replacements

Use $m\ge2$ groups of incidences at a city of masses $t_i\le1$ and sum two. Replace the city by $m$ sites, each holding one group. Between sites put any fractional spanning tree $z$ with degrees $2-t_i$. By this we mean nonnegative weights of total $m-1$ and $z(E(S))\le |S|-1$ for every nonempty subset. One such choice for $m>2$ is a mixture of stars whose center is $i$ with probability $(1-t_i)/(m-2)$. Its weights are
$$
                       z_{ij}=(2-t_i-t_j)/(m-2).
$$
For $m=2$ use the single unit link.

These replacements preserve subtour feasibility. A cut splitting both the sites and the remaining old cities has weight at least one in each. On the sites use the tree inequalities for the two parts. On the old cities add their two cut bounds and use fractional degree two at the removed city. A cut with one shore contained in the sites follows from their degree equations and the tree inequalities. Unsplit cuts keep their old bound. This argument also permits splitting incidence labels, and replacements can be performed one at a time.

## Creating the parity witnesses

Assume the balanced distribution hypothesis above. Replace groups of mass greater than one by complements, since the total at the city is even and has fractional mass two. On the positive labels the resulting family is still laminar. Indeed two original splits have an empty corner. Orienting each to its smaller shore preserves compatibility. If two oriented shores cover the whole set, their masses at most one force an empty intersection. Ignore empty groups and add all singletons and the full set as a root. Singletons have mass at most one. Every nonroot group has mass at most one, and the maximal proper children at each nonsingleton partition it.

At the root replace the city by the fractional tree of stars for its child groups. At each child site $i$, move all its original labels and an amount $1-t_i$ of its new internal incidences to one side of a new unit, leaving the other internal mass one at the other end. This is the two-site replacement. For example split off the same fraction $(1-t_i)/(2-t_i)$ of each internal label. For a link split at both ends take the product of the two proportions. The original links stay intact.

Call the end bearing the child group its representative. Its incidences are the group $A$, one new unit $e_A$, and a set of filler links $F_A$ of total mass $1-x(A)$. To process a nonsingleton group at its representative, form sites for its child groups, a site for its existing unit, and if necessary one site for its fillers. These all have mass at most one. Use the same star mixture and put a **new** unit at each child site as above. Earlier links keep their labels and weights. Continue down the tree. Do this at every original city. With $g$ nonroot groups including the added singletons, at most $3g$ vertices have been added. Indeed at a step with $k$ children the vertex increase is at most $2k+1$ and the child counts sum to $g$.

The final point has for each group a cut consisting of
$$
                         A\ \cup\ F_A\ \cup\ \{e_A\}.
$$
It was the cut of the representative itself and is now the cut of all its descendants. At the other endpoints of those links only the endpoints have moved. A balanced law on the final point has odd probability $2/3$ on $e_A$. By parity its odd signal can differ from the group's only when a filler occurs. The probability of this is at most the mean count on the fillers, bounded by $4(1-x(A))/3$. This proves (1) after contracting all replacements, which keeps the original exterior labels and gives a walk. 
Reduce positive odd counts to one and positive even counts to two. This preserves connectivity and parity. For each edge the mean now lies below or at its target. If needed, change some zero counts to two by randomization. This can reach the target because the largest attainable mean is $2-p_e$, at least $4x_e/3$ by the upper bound in (1) for a singleton. The final double probability is $(4x_e/3-p_e)/2$, at most $1/3$ by the lower bound there.

The hypothesis remains open. The [checker](check_incidence_groups.py) tests the expansion and cuts on examples with up to 208 vertices. It also checks 7,872 cuts in a separate tree experiment.
