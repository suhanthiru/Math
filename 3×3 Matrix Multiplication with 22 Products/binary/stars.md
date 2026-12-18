# Eight occurrences and five groups of three

All computations on this page are over $\mathbb F_2$. Use [trace order](README.md), so $T$ is the trilinear form $\operatorname{tr}(ABC)$. The collision expression has three marked products
$$
 x\otimes b\otimes c + a\otimes y\otimes c + a\otimes b\otimes z
$$
and twenty ordinary products. We count all 23 with multiplicity.

**Claim for three four-dimensional subspaces.** In each mode, a subspace $U$ equivalent by left and right basis change and optional transpose to any of the following contains at most seven factors.

| Rank table slot | Basis of $U$ | Rank-one elements $h_i$ in $U^\perp$ |
|---|---|---|
|327|1, 16, 96, 132|2, 8, 256, 360, 390|
|331|1, 16, 96, 290|4, 8, 128, 360, 390|
|345|1, 16, 100, 416|2, 8, 292, 360, 384|

No center or rank pattern is prescribed. Other four-dimensional subspaces require separate arguments. The dependencies are [the quotient ranks and point and line bounds](README.md), [row projections](rows.md), [at most five in any three-space](missplane.md) and [at most eight in any four-space](blockcross.md).

## A forced form of the exterior products

Assume $U$ contains eight factors. The remaining 15 terms project to an optimal decomposition of $T_U$. For these three spaces [flat15.rs](flat15.rs) gives one first-factor multiplicity profile even **before** symmetry reduction. This uses [the subspace and row projection inequalities](planes.md). If $h_0,\ldots,h_4$ are the five displayed matrices in the coordinate pairing, each of the five unit vectors of $(h_i(A))_{i=0}^4$ occurs exactly three times. The five $h_i$ form a basis of $U^\perp$.

For a matrix $h$ and a three by three matrix $P$, define a nine by nine paired matrix by
$$
 D(h,P)_{(j,k),(l,i)}=h_{ij}P_{lk}.
$$
The contraction of $T$ by $h$ is $D(h,I)$. If $h$ has rank one, the map $P\mapsto D(h,P)$ just embeds the two factors into three-dimensional subspaces of $B$ and $C$. In each exterior group the three simple pairs sum to $D(h_i,I)$. Minimality of the matrix decomposition forces their two sets of factors to span exactly these supports. They correspond to three coordinate projectors of an arbitrary basis in dimension three. Thus a partial sum is $D(h_i,P)$ with $P^2=P$. All masks in the same group commute, since they must be diagonal in a common basis. Conversely, commuting idempotents can be diagonalized in a common basis by taking successive images and kernels.

Identify $U$ with four-bit vectors using the displayed basis. Fix a linear section $r\mapsto f_r$ extending forms on $U$ to all first factors, as in [starbase.rs](starbase.rs). For each form the interior paired sum equals
$$
 M_r=D(f_r,I)+\sum_{j=0}^4 D(h_j,P_{rj}).
$$
Conjugating all the masks together amounts to a common change of basis in the inner index. It preserves every paired rank and all compatibility tests.

## A repeated point inside $U$

Suppose $d$ occurs twice in $U$. The other six terms represent distinct nonzero points in $U/\langle d\rangle$. Each line of this quotient contains at most three occurrences by the three-space bound. If a point were repeated, the three lines through it would account for at most $3\cdot3-2\cdot2=5$ occurrences in total. Write $m$ for the missing nonzero point. If $d\ne a$, necessarily $a\notin U$.

Consider the four forms $r$ with $r(d)=0,\ r(m)=1$. Each selects three of the six terms. Every two forms select exactly one common term. Thus the terms are indexed by the edges of the complete graph on the four forms. Any three forms are independent and their sum is the fourth.

Within a selected triple no two terms share a second or a third factor. If a marked term occurs it must be the one at $x$, and $b,c$ already occur twice each in the full list. For two ordinary terms, a shared second or third factor would allow a two-term basis change replacing one first factor by the sum of the two first factors. For example
$$
 u\otimes B\otimes C + v\otimes B\otimes E =
 (u+v)\otimes B\otimes C + v\otimes B\otimes(C+E).
$$
The projected sum is nonzero and the selecting form vanishes there, so it is different from $m$ and already occupied. This would create a repeated point modulo $d$, which is impossible. The identity preserves the W triple and $d$ twice.

It follows that $M_r$ has rank two or three. In fact each of the two factor lists has rank at least two. If both have rank two their unique relations have coefficients $(1,1,1)$. This vector has nonzero self-pairing, so the product of the two factor matrices still has rank two.

[triples.rs](triples.rs) enumerates all quintuples of idempotents by successive stabilizers. There are 58 idempotents, giving 656,356,768 tuples in 3,919,744 simultaneous conjugacy classes. The Python audit checks the latter count using the fixed-point sum and independently rebuilds the rank of every retained tuple. In each type at most two forms can have rank two. Thus for a feasible choice of $d,m$, choose the first two forms $r_0,r_1$ to require rank three.

[stars.rs](stars.rs) keeps one orbit representative for the first form and expands all images for the others. For a rank-three matrix, a simple term whose removal drops rank has factors in the two supports, with dual pairing one. This gives $7\cdot4=28$ possibilities. Match the common edge $01$ in the first two matrices, requiring their projectors to commute in each group. A residual rank-two matrix has three unordered decompositions into two simple terms. Try all six ordered splittings for each of the two residuals. The third form must permit the chosen edges $02,12$ and leave a simple $23$. Its two-term remainder after deleting $02$ has rank two. This tests rank-three roots by a removable-term index and rank-two roots directly. The fourth contraction follows by linearity.

The exterior points modulo $d$ can include at most one repeated pair. A triple would violate the line bound, and two doubled points would give six occurrences on a three-space through $d$. In particular after the first two forms at most one group can have both masks scalar. Every such group must retain a repetition after splitting by a third bit. To reconstruct the exterior, take the three simultaneous eigenvalue bits in each group. These and the unit vector specifying the group determine each exterior first factor modulo $d$. The joint projector for bits $\epsilon_k$ is
$$
 \prod_{k=0}^2 (P_{r_k j}+(1-\epsilon_k)I).
$$
There is at most one projector of rank two, for which we try all three decompositions. All other nonzero projectors have rank one. This reconstructs the length-21 list modulo $d$.

| Slot | Choices of $d,m$ | Empty at one form | Compatible edge labels reaching exterior test | Exterior assignments before splitting | Projected lists | Full lifts |
|---|---:|---:|---:|---:|---:|---:|
|327|105|50|0|0|0|0|
|331|105|28|1,192|0|0|0|
|345|105|50|151|37|105|0|

Each of the 105 lists passed a direct quotient check. Each failed the [central tangent test](tangent.py) at all 21 choices of distinguished pair. This test alone covers $d=a$. To handle arbitrary $d$, the program additionally tries every one of the $2^{21}$ choices of first-factor lifts for each list. The remaining contraction at $d$ must have rank two to complete the two products there. There were zero such contractions. [starproof.py](starproof.py) checks this by a separate affine-kernel enumeration in [crosslift.py](crosslift.py).

## Eight distinct interior points

Now $a$ lies outside $U$. The transverse point $x$ must lie in $U$. If it projected to the same unit vector as $a$, the three marked terms would comprise a whole exterior group with paired rank at most two. In any other exterior group it would require an intersection on both supports with the group of $a$. Their two rank-one $h_i$ would have the same left and right lines, so would be identical. This also shows directly that the optimal projected length-15 lists in these types cannot contain W. The cost $\rho$ of [the projected W problem](projected.md) is 15.

Fix the group $j$ of $a$. Its three first factors are $a,a,a+u$ with $0\ne u\in U$. The transverse pair $b\otimes c$ uses one basis vector and the nonmatching dual vector of this group, since $y\otimes c$ and $b\otimes z$ are the two pairs at $a$. In a suitable common basis write $P=E_{22}$ for the last term's projector and $N=E_{01}$ for the transverse pair, with indices starting at zero. Put $\alpha\in U$ such that $r(\alpha)=f_r(a)$ for all $r$. For the sum of the seven **ordinary** interior terms the previous formula becomes
$$
 M_r=D(f_r,I)+\sum_{\ell\ne j}D(h_\ell,P_{r\ell})
       +D(h_j,r(\alpha)I+r(u)P+r(x)N).
$$
There is no diagonalization requirement on the last summand. It can have a nontrivial nilpotent part.

Let $S$ be the set of eight interior points. The three-space bound gives at least three points selected by each nonzero form. There are 3,375 such sets, hence 27,000 choices of $S,x$. Write $n_r$ for the number of points selected in $S\setminus\{x\}$. Necessarily $\operatorname{rank}M_r\le n_r$. Also $u$ cannot lie on a line wholly contained in $S$. Otherwise the span of this line with $a$ contains three interior terms and all three terms in the distinguished exterior group.

[jordan.rs](jordan.rs) computes the rank-at-most-three tables for each $j$. It takes the 68,704 orbits of ordered quadruples of idempotents, then considers all conjugates of the distinguished matrix for each pattern of its three coefficients. In order of the bit mask $r(\alpha)+2r(u)+4r(x)$ the eight orbit sizes are $1,1,28,28,21,21,84,84$. Before considering those matrices the code can project out the three-dimensional second support of $D(h_j,-)$ and discard ranks above three. It constructs this projection on the nine unit vectors and checks that it kills all nine elementary blocks. The stabilizer of the quadruple removes redundant conjugates. [jordanproof.py](jordanproof.py) conjugates back to the fixed $P,N$, tests the matrices directly and compares the idempotent part of every table to the counts used in the repeated-point calculation.

For each $(j,S,x,\alpha,u)$ retained by the individual rank and line tests, choose a basis of four forms from those with $n_r\le3$. That such a basis can be chosen even after omitting forms with $n_r=3$ that admit rank two is checked on every branch. For each of those four forms the program tries all allowed roots. In each ordinary exterior group the chosen masks must commute. For every form in the span so far, the sum of the corresponding $M_r$ must meet the rank bound for the resulting form. These are necessary tests on every decomposition. There are no compatible quadruples.

| Slot | After individual ranks | After line bound | Choices of $j,S,x$ left | Product of four list sizes, summed | Compatible |
|---|---:|---:|---:|---:|---:|
|327|1,280|768|28|708,480|0|
|331|882|200|42|1,623,136|0|
|345|268|32|8|590,086|0|

## Reproduction

Use Python with assertions enabled and Rust edition 2021. The first command compiles the generator and the two repeated-point programs in a fresh temporary directory inside the project. The second regenerates the exterior-center tables and repeats the choice and compatibility tests. The [first manifest](proofs/stars.json) and [second manifest](proofs/jordan.json) include the raw enumeration counts and SHA-256 digests. Hashes detect changes. The exclusion uses the enumerations and the rank arguments above.

~~~
python -B starproof.py --replay
python -B jordanproof.py --replay
~~~

