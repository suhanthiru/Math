# Real weights in groups of up to three

Research note, 28 December 2026. This extends the [thirds construction](third-weights.md) to continuously varying weights.

Take at least three cities. Each internal tree node has three branches. A link follows the unique path between two cities. Its weight contributes to the load of each tree edge it traverses. An angle is a pair of branches at one node, and it contains the links whose paths cross between those branches.

**Theorem.** Let $x\ge0$ give load two at every edge of a trivalent tree with the cities as leaves. Assume

* every positive $x_e$ is at least $1/4$, and
* each angle at each internal node contains at most three positive links.

Then there is a probability law on connected even spanning multigraphs with mean exactly $4x/3$. No multiplicity exceeds two. Every unit occurs once with probability $2/3$ and twice otherwise. The construction permits deletion of all copies of a single unit specified in advance while preserving connectivity. In particular, for any metric costs, a tour of cost at most four thirds of the cost of $x$ exists.

The assumptions apply to $x$ itself, with no extremality, rationality or independence condition. At this weight threshold the only excluded angle consists of four quarters. The theorem does not settle the unrestricted metric conjecture.

## Triples and their ends

The links in an angle form a group of weight one. Measure a label of weight $w$ by $z=4w-1$. Three labels of weight at least a quarter have nonnegative measurements adding to one. Use these conventions to obtain triples.

* Split each link strictly above a half and below one into two equal labels. It always belongs to a group of two physical links. Its other group member has weight below a half.
* Split a unit into weights $1/2,1/4,1/4$.
* In a group of two halves, called a binary group, represent one half by a single label and the other by two quarter labels. This last representation is local to the group. Only physical link counts will be glued. The choice of which half is single will be addressed explicitly.

On a tree edge with two internal ends compare the two partitions of its crossing links into two groups of weight one. When they coincide the edge is **aligned**. Otherwise it is **mixed**. The intersection cells then have equal weights on opposite diagonals, say $w$ and $1-w$ with $1/4\le w\le1/2$. For $w<1/2$ each smaller cell is a single label. For $w=1/2$ each cell is a half or two quarters. There is at most one two-quarter cell in each row and each column by the three-link assumption. Therefore one diagonal consists entirely of single halves. Select that diagonal, breaking ties once per edge. In a binary group take the selected half as the single label for this edge.

A mixed edge now exchanges the two selected singletons, called **pivots**. The other two labels of a triple stay together, keeping their individual weights and names, using the same formal quarters on both sides of the edge for an artificially split half. Write the two partitions as
$$
 \begin{array}{c|cc}
 \text{here} & A=(x,a_1,a_2)&B=(y,b_1,b_2)\\
 \text{there}&H=(y,a_1,a_2)&K=(x,b_1,b_2).
 \end{array}
$$
Here $x,y$ are names with the same measurement $z$. Write $a,b$ for the measurements of $a_1,b_1$.

A physical group continues intact through aligned edges. Its occurrences form a chain since they are the consecutive angles of the common path of its links. Each end has a pivot from a mixed edge or an arbitrary pivot if it is a leaf. For a binary group at a leaf use the single half of the chosen representation. A nonbinary group **changes** if the two pivots differ. Treat binary groups as unchanged. We initially work as though their single halves agreed at both ends.

## Inactive pairs

Use [local partial cycles](local-angles.md), measuring probabilities in units of $1/27$. At every node take active outcomes of mass 18, with one link from each triple. For each triple take inactive outcomes of mass three selecting a pair within this triple only. Write $r_i$ for the mass of the pair omitting its label $i$. The desired active incidence at $i$ is
$$
                 q_i=3+6z_i+r_i .
$$
The total incidence is then $6+6z_i=24w_i$, so the partial cycles will have mean $8x/9$.

Flag a node when all directions are mixed and exactly two groups change, with the following exception. When a binary group must exchange different halves on its two incident mixed directions, leave this node unflagged. A mixed edge is **promoted** when both ends are flagged and both groups sharing the edge at each end change. There is at most one promoted edge at a node. In particular a promoted pivot cannot occur in a group continuing across an aligned edge.

Give a pivot with measurement $z$ the omission mass $p=P(z)$, or $p=S(z)$ on a promoted edge, where
$$
\begin{aligned}
 P(z)&=\max\{1-8z/5,\ (11-12z)/15,\ 3(1-z)/5\},\\
 S(z)&=\min\{1+z/5,\ (23-21z)/15,\ 9(1-z)/5\}.
\end{aligned}
$$
For a changed group this specifies two masses. Use the balance to three for the third. For an unchanged group use $p=P(z)$ for its sole pivot, and for the next label of measurement $a$, with $b'=1-z-a$, use
$$
 r_{a_1}=(3-p)/2+
 \begin{cases}
 -(a-1/2+2z/3)&a>1/2,\\
 b'-1/2+2z/3&b'>1/2,\\
 2(b'-a)/3&\text{otherwise}.
 \end{cases}
$$
The last mass is the balance to three. The adjustment is antisymmetric in $a,b'$ and continuous. It favors retaining the larger of the two labels. All these masses are nonnegative. For changed groups $P\le1$ and $S\le16/15$ suffice, and for unchanged groups the absolute bias is at most $1/2$. At a binary group $z=1$ and the inactive pair always contains one copy of each half.

## Active tables

For an aligned or leaf direction use the following joint active table with the given individual margins.
$$
                     T(i,j)=(q_i+q_j-6)/3.                            \tag{1}
$$

On a mixed edge use the ordered names above. Encode each of $A,B,H,K$ by a digit, respectively $l,v,h,k$.

* A zero denotes an unchanged group.
* Digits one and two give the index of the other pivot among the two remaining labels.
* Digits three and four give the same information when that other pivot is promoted.

Let $c$ be one if both local groups change at a flagged node, and zero otherwise. Use $f$ similarly at the other end. Thus $cf=1$ exactly for promotion of this edge. Let $L,V,H_1,K_1$ denote the omission masses of the first remaining label in each respective group. Put
$$
 R=6a+p+L+H_1,\qquad C=6b+p+V+K_1,\qquad M=12-6z,\qquad
 J=(R+C-M/2)/2+\Delta .
$$
Use the following table with rows in $A$ and columns in $B$.
$$
 T=\begin{pmatrix}
 6z+2p&3-p-K_1&K_1\\
 3-p-H_1&J&R-J\\
 H_1&C-J&M-R-C+J
 \end{pmatrix}.                                                        \tag{2}
$$

Here is a full definition of the correction. Use all 16 orientations obtained from interchanging the two remaining labels independently in each column of the display of $A,B,H,K$, interchanging the columns, and interchanging the ends. A label interchange affects both ends, swapping digits one and two, three and four. Give an orientation sign minus for an odd number of label interchanges, plus otherwise. Keep the orientations giving the lexicographically smallest word $lvhkcf$ in their own coordinates. Average, over those orientations, the sign times the scalar product of the row below with
$$
               (1,z,a,b,(z-1/3)_+,(z-1/2)_+,(z-2/3)_+)/720
$$
in the new coordinates. Missing rows give zero. There is one boundary convention. At $z=1$ if both groups at either end are unchanged, use zero.

```text
001101    24     0     0     0     0     0     0
011100     8    36   -48     0     0     0     0
011101   299  -117     0  -615     0     0  -414
011200   180     0     0     0     0     0     0
011201   180    18     0  -681  -171  -120     0
031100   -28     0     0     0     0     0     0
031101   260     0  -576     0     0     0     0
031200    68     0     0     0     0     0     0
031201     0     0   102  -186     0     0     0
111100    24     0  -720     0     0     0     0
111101    24     0     0  -432     0     0     0
111111    24     0     0     0     0     0     0
111201     0   -56   136  -728  -168     0     0
112200   -24     0     0     0     0     0     0
112201    24     0     0     0     0     0     0
112211    24     0     0     0     0     0     0
```

The correction changes sign on swapping either pair of remaining labels, and is invariant under column or endpoint reversal. Consequently (2) is independent of the naming. Its row and column sums are the required active incidences. Looking back from the opposite end gives exactly the same full distribution of unordered pairs. The lower right block and the pivot pair are unchanged. The other four entries copy precisely the pairs with a pivot in the opposite inactive laws, while an inactive pair of remaining labels has mass $p$ on both sides. There is also empty mass three.

## Reversing a binary group

Choose one representation of each binary group along its entire chain for use on aligned edges. At a mixed edge the selected pivot may require the opposite representation. To convert a table index back to the chosen order, change the three entries on that index, holding the other index fixed, by
$$
                   (a,b,c)\longmapsto(b+c,a/2,a/2).
$$
The margins $(9,9/2,9/2)$ are preserved. After identifying the two quarter labels with their physical half the table gives exactly the original physical pairs. The same is true for the inactive pairs. The map causes no condition on artificial names at another node. At a node where the group meets two mixed edges we can choose its outgoing representation as reference. Only the incoming index may then require conversion. Along an aligned chain a mixed end can require conversion on either side. This explains the exception to flagging and the extra cases in the verification.

## Reduction to a finite verification

At a node the three active pair tables must admit a common joint law on the $3^3$ choices of labels. We give the details of the exact finite argument. The [rule](triple_rule.py), [corner generator](triple_corners.py), [marginal cone](triple_margins.py) and [checker](check_real_triples.py) use only standard Python, integers and fractions. Run the checker with assertions enabled.

Number the groups cyclically from zero. Direction $i$ is shared by groups $i,i+1$ with indices taken modulo three. Rotate so the $m$ mixed directions come first. At each group use index zero for the outgoing pivot toward $i$ and index $u_i\in\{0,1\}$ for the incoming pivot from $i-1$, with one denoting a change. For a direction continuing along a chain use the pivot at the corresponding far end. The binary convention uses $u_i=0$ and a separate conversion bit. Write $X_i$ for the three normalized weights in this order. Thus a mixed direction requires
$$
                          X_{i,0}=X_{i+1,u_{i+1}} .
$$

If there are two changed groups and all directions are mixed, first consider whether their common edge is promoted, subject to the binary exception. In all other cases no edge here is promoted. This fixes the omission masses and the local digits. For each mixed direction try the following remote data independently.

1. Try $h,k$ from $\{0,1,2\}$ and also $(0,3),(0,4),(3,0),(4,0)$. These exhaust the possibilities. If a different edge is promoted at the far end, the two changing groups there are precisely those on that other edge. Thus one group here must be unchanged.
2. Allow $f=1$ only if both remote groups change and their other pivot weights are equal. Indeed at a flagged remote node the third group is unchanged. Its pivot at the two other mixed edges has the same weight, so both changes meet that weight. Impose $cf$ equal to the promotion decision here.

For fixed digits all formulas are affine on the regions obtained by cutting each normalized coordinate at
$$
                              0,\ 1/3,\ 1/2,\ 2/3,\ 1 .
$$
At $z=1$ the checker includes both the boundary convention and the limit from below. With a binary conversion the incident mixed weight is fixed at $z=1$. Every other mixed weight here is then forced to zero or one since the two neighboring groups have normalized weights $(1,0,0)$ in some order. Thus only actual boundary values are needed in a conversion case.

The possible additional equalities from $f=1$ are especially simple. The two unexchanged pairs have equal total $1-z$. Either their first entries coincide or the first matches the opposite second entry. This exhausts the two ways any selected entries could be equal. For each mixed direction try no additional identification and both identifications separately. Merge equal variables. The remaining equations are group sums one, with integer coefficients counting repetitions. To find every vertex of each region, choose a maximal independent set of columns of that system, set the other coordinates to breakpoints, and solve on the independent columns. Indeed at any vertex the columns for coordinates strictly between breakpoints must be independent, or a small perturbation in both signs is possible. Extend them to a basis. The generator solves by determinants, discarding negative coordinates and checking all equations. It can overcount. The common denominator of the resulting normalized coordinates is 12.

A group touching no mixed direction need only provide a vector $q$ for (1), with entries at least three and sum 18. By convexity and relabelling we only need $(12,3,3)$ in this position. With no mixed directions this leaves one system. Otherwise all groups touching a mixed direction are included in the calculation of vertices.

## Exact marginal inequalities

For clarity, the checker derives all the linear inequalities it uses. Let $s$ be a function on the 27 triples which is a sum of three functions of coordinate pairs. Its 19 values at triples having a zero coordinate are independent and determine the others by
$$
 s_{ijk}=s_{ij0}+s_{0jk}+s_{i0k}-s_{i00}-s_{0j0}-s_{00k}+s_{000}.
$$
Conversely this formula extends arbitrary values there to such a function. Given matching one-coordinate margins on the three tables, the integral of $s$ is well defined by the right side, using just the pair tables. The same formula proves that different pair representations of $s$ give the same integral, since the single-coordinate and constant terms cancel according to the common margins. By finite-dimensional separation the three tables admit a nonnegative joint array exactly when this integral is nonnegative for every pointwise nonnegative such $s$.

Start with the nonnegative orthant on the 19 values. Add the other eight inequalities one at a time. Keep the extreme rays already satisfying the new inequality, adding the intersections of the new equality with two-dimensional faces having opposite signs on their two rays. This is complete because any newly created ray has its relative interior in an old face of dimension two. In a pointed cone two rays span a two-dimensional face exactly when the common active inequalities vanish on no other extreme ray. The checker uses this test with exact zero sets and integer combinations. At least 17 common active inequalities are necessary since the cone has dimension 19 throughout. The resulting list has 207 rays.

For each of these linear functionals take the **minimum contribution separately on each direction** over the permitted remote choices. Their sum is the minimum on the product of the three lists. The matching margins are checked first. Every sum is nonnegative. The counts below omit the single system with no mixed directions. Systems use distinct pair tables per direction within each profile.

| Mixed directions | Profiles including conversion and promotion | Systems |
|---|---:|---:|
| 1 | 369 | 4,744 |
| 2 | 3,622 | 611,543 |
| 3 | 1,737 | 3,226,058 |

The checker also compares the two ends of each interface on 882 distinct inputs. Integer scale 207,360 is for this verification at region vertices only. No universal denominator is asserted for the walk law. Since all the individual tests are affine on the stated regions once the discrete choices are fixed, the vertex checks prove compatibility everywhere.

## From the arrays to walks

Take the local active arrays just proved, add the three inactive laws and glue down the tree by conditioning on the actual pair of links or the empty outcome. Forget any auxiliary subdivisions of names when comparing physical pairs. Every physical multiplicity propagates along its entire path, and every leaf has load zero or two. This gives the [partial-cycle condition](local-angles.md) with exact mean $8x/9$.

Root at an internal node on the path of the prescribed unit, or anywhere internal without a designation. Use all three root groups and the group between children at every other node. They partition the physical links. Each group is missed with probability $2/9$. On a miss add a double of one link chosen with the group's original weights. The new means are $4x/3$, parity is preserved and no multiplicity exceeds two. Every designated group is now hit. Induction joins both child pieces at each nonroot node, and the three root groups join the top pieces around a triangle. Losing any one root group preserves connectivity. An original unit fills a group alone and has one copy on the active event of probability $2/3$, two otherwise. Shortcutting a walk of at most mean cost proves the theorem.

Run `python -B check_real_triples.py` from this directory with assertions enabled.
