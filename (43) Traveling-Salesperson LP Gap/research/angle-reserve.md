# An eleven-city obstruction to reserving doubled links

Research note, 28 December 2026.

At a node of a tree of tight cuts, regard the directions as vertices and the angle weights as edges of a simple graph. Parallel names between the same two directions have been added together. The resulting vector $y$ is a subtour point, by lifting every cut to the union of the corresponding branches. In fact any subtour point occurs this way at the center of a star.

For an edge of weight $t$ set
$$
           h(t)=(2t-1)_+^2,\qquad p(t)=8t-2h(t).
$$
Use masses in units of $1/9$. The [quadratic pair calculation](quadratic-pairs.md) suggests asking for a multigraph of degrees zero or two with mass $p(t)$ of using an edge once and $h(t)$ of using it twice. Every vertex is then active with mass eight. This question retains the count in each whole angle and allows the pair tables at a direction to vary.

Consider reserving a common mass $\sigma$ for all doubled edges, with no single edges in those outcomes. Let $\mu_*$ be the unique solution of $5(2w-1)^2=24(1-w)^2$ between $3/4$ and $4/5$. The following family shows why this restriction fails above that threshold even though the desired walk distribution exists.

## A sharp conflict between two parts of one graph

Take three vertex sets $A,B,C$ of sizes $3,3,5$. For $3/4\le w\le4/5$ use these links and weights.

| Links | Weight each |
|---|---:|
| Triangle in $A$ | $1-w/2$ |
| Matching between $A$ and $B$ | $w$ |
| Triangle in $B$ | $(7w-4)/6$ |
| All links between $B$ and $C$ | $2(1-w)/3$ |
| Five-cycle in $C$ | $w$ |

The degrees are two. The [checker](check_angle_reserve.py) verifies all 1,023 cuts up to complements at each endpoint, which suffices by linearity.

In a common reserve with no singles, at most two doubles inside $C$ can occur in any outcome. Thus $2\sigma\ge5h(w)$. Across the three-edge cut of $A$, parity permits at most two singles in any outcome, so $3p(w)\le2(9-\sigma)$. Together these require $5(2w-1)^2\le24(1-w)^2$, which fails above $\mu_*$. This rules out the stated reserve method even allowing an arbitrary coupling inside and outside the reserve.

To check actual feasibility the checker includes 16 rows, symmetrized by simultaneous permutations of $A,B$ and all dihedral symmetries of $C$. In each row the first field gives vertex-disjoint cycles. A word of length two means a doubled edge, and symbol A denotes vertex ten. The second field gives extra links to add twice for connectivity. The last three fields are nonnegative coefficients $a,b,c$ giving total orbit mass
$$
                 a(1-u)^2+2bu(1-u)+cu^2,\qquad u=20w-15 .
$$
Each component of the coefficient vector sums to one over the table. For each edge, the probabilities of single and double use before the extra links are exactly $p(t)/9,h(t)/9$. The mean number of extra pairs is at most $2t/9$. The checker compares coefficients in this same quadratic basis. It recovers the middle coefficient of each target from twice the value at the midpoint less the average endpoint value. No weight crosses a breakpoint. All 960 images after adding pairs are connected and even. Thus this whole family has a four-thirds cover.
