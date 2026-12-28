# Weights in thirds on any trivalent tree of tight cuts

Research note, 28 December 2026. The size of the tree and the intersections of its link paths are unrestricted.

**Theorem.** Suppose at least three cities are leaves of a tree with trivalent internal nodes. For every tree edge the links crossing the corresponding cut have total weight two. If $x\ge0$ and $3x$ is integral, there are **648 equally weighted connected spanning even multigraphs**, with repetitions allowed, using every link $e$ exactly $864x_e$ times in total. No row uses a link more than twice. Every weight-one link is used once in two thirds of the rows and twice in the others. For any one such link designated before the construction, all copies can be removed from each row without losing connectivity.

Thus the metric tour bound is $4/3$ for every such point. Choose a row of at most average cost and shortcut an Euler tour. The same cover properties apart from the specific row count extend by convexity to mixtures, of the stated points. When designating a weight-one link it remains a unit in every positive summand, since every link belongs to an angle of total weight one.

[Jin, Klein and Williamson](https://arxiv.org/pdf/2211.04639#page=4) give background on half-integral cycle cuts. The theorem here applies in particular when the tight sets form a hierarchy off a single city in which the children of each set, together with the exterior, form a cycle with weight one on every adjacency. Consecutive intervals of children are then tight, so each such cycle can be refined into binary joins. We require neither a bound on support excess nor separation of long common segments.

## What needs to be coupled

Replace $e$ by $3x_e$ distinctly named copies of weight $1/3$, called labels. Draw each as a path through the tree. An angle at an internal node is specified by two of its three directions. Its links have weight one, by solving the three cut equations there. Hence each angle contains a **triple** of labels. The three triples at one node are disjoint.

Use masses in units of $1/27$. At each node take the following rows of labels.

* In mass 18, choose one label from each of the three triples.
* For each triple $A$, in mass 3 choose two distinct labels from $A$ and none elsewhere. Write $r^A_i$ for the mass of this choice omitting $i\in A$.

Require each label to occur in mass 8. Its first-kind mass must be $5+r^A_i$. For the two triples $A,B$ sharing a direction $f$ write $K_{AB}(i,j)$ for the first-kind mass choosing $i\in A$ and $j\in B$. Its row and column sums must be $5+r^A_i,5+r^B_j$.

On $f$ the full outcome is an unordered pair or empty. Its masses are the entries of $K_{AB}$, the three within-triple pairs for each of $A,B$ with masses given by $r^A,r^B$, and empty mass 3. We need the very same law at the other end. The additional condition at a node is that its three pair tables be the marginals of **one** nonnegative array on the 27 choices of three labels.

The construction below uses multiples of $1/24$ in these units. Once these two requirements hold, multiply by 24 and attach the node rows down the tree, permuting each child's rows to agree with its parent on every interface outcome. Membership of an individual label propagates along its entire path. This gives 648 global rows. The selected labels form an even multigraph because each leaf sees zero or two. A label is selected in $8\cdot24$ rows.

To finish, root at any internal node on the designated unit path, or at any internal node if there is no designation. Use all three triples there, and the triple between the two children at every other internal node. These groups partition the labels. In each group, exactly $6\cdot24$ rows miss it. In these rows double one label, using each of the three labels on $2\cdot24$ misses. Every label now has total multiplicity $12\cdot24$. All copies of a physical link belong to the same group, so its multiplicity is at most two. Every group has been hit. The two child pieces are therefore joined at every nonroot node and the three pieces at the root are joined around a triangle. Even dropping any one root group preserves connectivity. This proves all the conclusions given the local requirements.

## The labels that separate

On an internal tree edge the six labels are partitioned into two triples at each end. If the two partitions coincide call it **aligned**. Otherwise call it **mixed**. A mixed edge always exchanges one label in each direction. Indeed the two partitions have intersection sizes two and one in each row and column. Use the size-two intersections to identify the corresponding triples. Call the single exchanged label in each triple its pivot at that end of the triple.

A triple $A$ occurs along a chain of angles joined by aligned edges, possibly just one angle. In fact the three labels share those two incident edges at every occurrence. The intersection of their three paths is itself a path and wherever two consecutive edges are shared these labels make up their entire angle. At the two ends of this chain are mixed edges or leaf edges. On a leaf edge choose a pivot in $A$ arbitrarily. Thus $A$ has two pivot choices. Say that $A$ **changes** if they differ.

Flag a node if all three of its incident edges are mixed and exactly two of its triples change. Assign each mixed edge $f$ a number $p_f$ by the following rule.

* Use $1$ if both ends are flagged and, at each end, both triples incident to $f$ change.
* Otherwise use $1/2$.

On leaf edges use $1/2$. If a triple occurs at more than one node, its two end nodes touch aligned edges and cannot be flagged. Its two numbers are then both $1/2$.

For a changed triple give each pivot $i$ the value $r^A_i=p_f$ of its own end edge. Give the third label the balance to total three. For an unchanged triple give its unique pivot $1/2$ and the other two labels $5/4$ each. On any mixed edge, each pivot there consequently has value $p_f$. All these values are positive.

## The pair tables

At an aligned or leaf edge use
$$
                  K_{AB}(i,j)=(4+r^A_i+r^B_j)/3.                     \tag{1}
$$
Both triples have their two end numbers equal to $1/2$ at an aligned edge. The same holds at a leaf edge, because the incident node cannot be flagged. Hence the entries of (1) are multiples of $1/24$. The displayed sum requirements and agreement on an aligned edge are immediate.

For a mixed edge use the following names at its two ends.
$$
 \begin{array}{c|cc}
      &\text{first triple}&\text{second triple}\\ \hline
 v&A=(x,a_1,a_2)&B=(y,b_1,b_2)\\
 w&A'=(y,a_1,a_2)&B'=(x,b_1,b_2)
 \end{array}
$$
Use $p=p_f$. Indices $i,j$ below range over $1,2$ and a bar interchanges them. Define
$$
\begin{aligned}
 K_{AB}(x,y)&=2+2p,\\
 K_{AB}(a_i,y)&=r^{A'}_{a_{\bar i}},\qquad
 K_{AB}(x,b_j)=r^{B'}_{b_{\bar j}},\\
 R_i&=2+p+r^A_{a_i}+r^{A'}_{a_i},\qquad
 C_j=2+p+r^B_{b_j}+r^{B'}_{b_j},\\
 K_{AB}(a_i,b_j)&=(R_i+C_j-5)/2+\Delta_{ij}.                         \tag{2}
\end{aligned}
$$

Usually $\Delta=0$. The only exception is when all four triples change and exactly one endpoint is flagged. In this case let $\epsilon_i^v$ be $+1$ if $a_i$ is the **other** pivot of $A$, and $-1$ otherwise. Use $\eta_j^v$ for $B$ and the analogous signs at $w$ for $A',B'$. With $h$ the flagged end and $l$ the other, set
$$
       \Delta_{ij}=(\epsilon_i^h\eta_j^h-\epsilon_i^l\eta_j^l)/8 .
$$
This convention is independent of which end was called $v$.

Here $R_1+R_2=C_1+C_2=10$, and $\Delta$ has zero row and column sums. The lower two-by-two table therefore has margins $R_i,C_j$. Adding the first column or row gives the required $5+r$ margins. The two-by-two table and the $xy$ entry are unchanged at the other end. Each of the four other cross entries at $v$ is precisely a within-triple pair at $w$, with the correct mass by the first two lines of (2). Within-triple pairs of two unexchanged labels have mass $p$ at both ends. This checks the full interface.

## Verification at a single node

The [integer checker](check_third_weights.py) verifies the existence of the joint three-label array, including nonnegativity of all the pair tables. Here is the enumeration argument so the scope of the check is explicit.

Index the three triples $0,1,2$ cyclically and let direction $i$ be shared by triples $i,i+1$. By rotating, the mixed directions can be taken to be a prefix. Record one change bit $u_i$ for each triple. At a node with three mixed directions all six permutations of the triples are available by symmetry, so only the number of changes matters. Otherwise use all eight bit patterns. In triple $i$ give the pivot toward direction $i$ index zero, and that toward direction $i-1$ index $u_i$. For a direction continuing through an aligned chain use the pivot at its far end in this naming. Its number is $1/2$.

For each mixed direction list the possible far data in (2). In each of the two triples put the local pivot at index zero, then put the other pivot first among the two remaining indices if there is one. Break any tie arbitrarily. The far triple is ordered with its exchanged pivot first and the same order on its remaining labels. Only the two far values at the first unexchanged positions, $p$, and the $11$ entry of $\Delta$ are needed.

1. If at least one far triple is unchanged, $p=1/2$ and $\Delta=0$. One far value is $5/4$. The other belongs to $\{1/2,1,5/4,3/2,2\}$. This includes a far triple whose other pivot has value one.
2. If both far triples change, each has other pivot value $1/2$. Indeed an unflagged end cannot give value one there, including if an aligned chain intervenes. At a flagged end both incident triples already change, so the third is unchanged and each other direction touches it. Thus for $p=1/2$ the possible far values are $1/2,2$, and for $p=1$ they are $1/2,3/2$.
3. In the second case if either local triple is unchanged, only $p=1/2,\Delta=0$ is possible. If both change, try the far end both flagged and unflagged. When both ends are flagged use $p=1$, otherwise use $1/2$. If exactly one end is flagged, $\Delta_{11}$ vanishes when the two far values agree and is $+1/4$ or $-1/4$ otherwise, positive for a local flag. The other three entries follow from the zero sums.

These lists are allowed to overcount. Once the three choices are made, all local $r$ values and the three tables are determined. The checker uses only integer arithmetic scaled by 24. It constructs a three-dimensional array by filling the first slice with a bounded transportation flow and the second with another, then taking the residual for the third. **Every resulting array is checked directly**, including its 27 pair sums, nonnegativity and total mass $18\cdot24$. Hence no completeness assumption on the flow routine is required.

| Mixed directions | Cases |
|---|---:|
| 0 | 8 |
| 1 | 108 |
| 2 | 1,460 |
| 3 | 10,642 |

The 12,218 systems have 219,309 positive triple entries in the computed arrays. The checker also compares both full pair laws directly on 86 distinct ordered sets of mixed-edge data.

An [independent assembly test](check_third_assembly.py) computes the triples and simultaneous node flags directly from labelled paths. It reuses the table and array routines. It checks the eight possible roots in the ten-city example in the assembly script with tree $(1,((((2,6),(3,9)),(5,7)),(4,8)))$, then 26 generated trees. The first example has two exceptional paths with adjacent retained edges. In the displayed tree the node joining $26$ and $39$ has just one passing link of weight at least $1/2$, namely $23$ of weight $2/3$, so the heavy-link condition alone does not prove this case. The tests construct 22,032 walks and check 66,096 deletions of root groups.

The proof uses that the only mixed split of two triples exchanges **one** label. With four labels per angle a two-by-two exchange becomes possible as well. Arbitrary real points and hierarchies with higher-degree tight pieces remain open in this work.

## Replay

From this directory run both checks with standard Python and assertions enabled. The first checks the finite tables used by the proof. The second tests assembly on specific trees.

    python -B check_third_weights.py
    python -B check_third_assembly.py
