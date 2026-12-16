# Row and column constraints in a binary collision

All ranks in this note are over $\mathbb F_2$. Use the trace convention and the quotient table of the [main note](README.md). A **row space** here means a subspace $V_u=\{uv^\mathsf T:v\in\mathbb F_2^3\}$ for one nonzero $u$. Use transposition and exchange the other two tensor factors to get the column versions. In coordinates with $u=e_0$, deleting the top row in $A$ also removes column zero of $C$ from the tensor.

### Results

* In every length-23 decomposition, the number of first factors in any $V_u$ is at most six, with multiplicity. The bound is attained.
* In a putative $W$ decomposition, pass to the length-21 quotient by the center $p$ of the first mode. Suppose the matrix induced by $p$ modulo $V_u$ has rank two. Then **at most four** first factors lie in the image of $V_u$. In particular, for an invertible center the low representatives form a subset of the $7\times7$ array $(uv^\mathsf T)_{u,v\ne0}$ with at most four in every row and every column. For a rank-two center the row assertion holds when $u$ is outside its image.
* A separate check rules out $W$ in a family attaining six in the full tensor. The hypothesis on the span of the exterior products is stated below.

The computer proofs use the unconditional binary quotient table, including the published lower bounds of 15 at slot 410 and 14 at slot 249. The point and full rank bounds come from the [December proof](https://arxiv.org/html/2612.19539v1). To reproduce the row results from this folder run the following commands. The optional ungrouped run also tries all 315 choices at the indicated step.

~~~
python -B rowcert.py --ungrouped
python -B replay.py --replay c410
~~~

The first command rebuilds slot 410 with the Python classification and slot 249 with Rust. The second repeats the independent Rust computation at slot 410. Compilations and temporary outputs stay under this folder.

## A general test with two projections

Write $Q=T_U$ for the tensor after a first-mode quotient by $U$. Let $r$ be the number of products. Denote by $V$ the image in that quotient of the top-row space, of dimension $d>0$, and let $m$ products have first factor in $V$. Let $S$ be any first-mode subspace of the quotient containing $V$. Suppose $n$ products lie in $S$, and that quotienting $Q$ by $S$ has rank at least $b$.

For the $r-n$ exterior products the pairs $(A_i\bmod S)\otimes B_i$ span a space of dimension at least $b$. Otherwise, expanding in a basis chosen from these pairs uses fewer than $b$ products. On column zero of $C$ the tensor vanishes after the quotient by $S$. The coefficients of that column on the exterior list are thus three relations on those pairs. Their rank is at most $r-n-b$. In particular, one can restrict the column variables to a subspace of dimension
$$
 k=\max(0,3-r+n+b)
$$
annihilating all exterior contributions.

The restricted target, with first factor in $V$, has $B$-flattening rank $dk$. Indeed the top row contributes the identity pairing between three column coordinates of $B$ and three entries of column zero in $C$, independently for each independent top-row coordinate surviving in $A$. Equivalently the map from the dual of $B$ is the tensor product of the quotient onto $V$ with a surjection onto $k$ coordinates.

Only the $n$ interior terms remain. The $B_i$ in that list have at most $n-dk$ independent relations. Projecting their first factors further by $V$ gives a zero tensor, hence
$$
 \dim\operatorname{span}\{(A_i\bmod V)\otimes C'_i : A_i\in S\}\le n-dk ,
$$
where $C'_i$ denotes the restriction to those $k$ column coordinates. The nonzero $C'_i$ with $A_i\notin V$ span at most that dimension. To see this, choose a basis from the simple pairs and take their right supports. Restricting once more to kill that span leaves only the $m$ row terms. Consequently
$$
 m\ge d\max(0,k-(n-dk)).
$$
If $m\le M$, this gives the following capacity, implemented in [residualcap.rs](residualcap.rs).
$$
 n\le \left\lfloor\frac{(d+1)(r-b-3)+\lfloor M/d\rfloor}{d}\right\rfloor .
$$

For $S=V$, already $m\ge d\,k$ gives $m\le d(r-b-3)/(d-1)$ if $d>1$. A value $r-b<3$ is impossible by the same inequalities. For $r=23$, $U=0$, $d=3$ and $b=15$, this first step gives seven. In the point case with $r=21$, $d=3$, and $M=4$, subspaces with bounds $14,13,12$ have capacities $5,7,8$, respectively. These are constraints on profiles under the given hypotheses. They do not raise the unconditional table entries.

## Full tensor and slot 410

A quotient by the top row is the $2\times3$ by $3\times3$ tensor. For an optimal 15-term decomposition its pairs $\bar A_i\otimes B_i$ are independent. In their span the only nonzero simple matrices are these fifteen themselves.

Here is the finite proof of the last assertion. [rect.py](rect.py) uses slots 248 and 249 to force distinct first factors in the six-dimensional space, and slots 88, 91 and 92 to forbid pairs on 245 projective lines. It enumerates 472,962 cliques of size 15 and tests the 63 slice ranks. This leaves 350,784 labeled profiles, or 454 under $\mathrm{GL}_2\times\mathrm{GL}_3$. The paired search uses the $9\times6$ rectangular slices directly. After restricting only the first assignment by the inner group, there are 31,590 nodes and eight leaves. Each leaf is checked against the full tensor modulo the deleted row. Explicit changes of coordinates send two leaves to the first and six to the second of [the two representatives](projected410.txt). The script tests all $63\cdot511$ possible nonzero simple matrices for membership in each span. The [Rust replay](proofs/c410.json) instead uses more capacity inequalities, finds the two representatives from 264 profiles, and tests subset sums.

Suppose seven terms lie in the row. The 16 exterior pairs modulo that row have span dimension at least 15. If independent they cannot contribute to column zero, which requires nine $B$ directions. If the dimension is 15, choose a basis of 15 from them. It gives an optimal decomposition of the rectangular tensor. The extra pair must duplicate one from the basis. The sole relation therefore uses only one $B$ direction. Together with seven row terms this still cannot supply nine. This proves the full bound of six.

## Point quotient and slot 249

Write $U=\langle p\rangle$ and suppose the projection of $p$ onto the lower two rows has matrix rank two. Normalize that projection to the matrix with rows $(0,1,0),(1,0,0)$. We may add either lower row to the top row and hence take $p=80$ or $84$ in bit notation according to whether its rank is two or three. These choices cover both ranks after any change of basis on the lower two rows and the three columns. The subspace $U+V_{e_0}$ has label 249. Its stabilizer preserves the top-row space, which is the unique three-dimensional row space in it. A transpose cannot exchange it with a column space inside the four-dimensional space, since their sum would have dimension five.

The 14-term classification in [suball.rs](suball.rs) has 1,587 labeled profiles and 83 symmetry representatives. All completions are enumerated, with 504 leaves before permutations of equal first factors and 117 [lists](projected249.txt) from three successful profiles. [rowpoint.py](rowpoint.py) tests all $2^{14}$ subset sums per list. Across these spans there are 1,638 original nonzero simple elements and 333 additional ones. Every additional simple element is the sum of **two** basis elements with equal quotient first factor and independent $B$ factors. The listed profiles have no first factor appearing more than twice.

Assume $m\ge5$ factors in the image of the top row in the point quotient. The dimension $t$ of the exterior column-zero coefficient span must satisfy $m\ge3(3-t)$, and $t\le21-m-14$. Thus $m\le6$. At $m=6$ the 15 exterior pairs must have dimension 14 and their sole relation would need at least three $B$ directions. The simple-element computation bounds this by two. At $m=5$ one needs $t=2$, with 16 exterior pairs of span dimension 14.

Choose 14 independent pairs from those 16. Each extra pair is in their span. The two relations together must use at least four independent $B$ directions since $9-5=4$. Each uses at most two. Therefore the extras come from two disjoint repeated pairs with all four $B$ vectors independent. In each group the three exterior $B$ factors have the form $B_i,B_j,B_i+B_j$. The column-zero vectors of their $C$ factors all equal the same nonzero $d$ within this group. The two groups use independent vectors $d_1,d_2$.

The following linear calculation in [rowfive.py](rowfive.py) finishes this case.

1. Write $r_i$ for a freely chosen top row after choosing the unique representative with bit 16 zero modulo $p$. The extra product has row $r_*$. In each triple the contribution on column zero is the sum of two terms with pairs $(r_i+r_*)\otimes d$ and $(r_j+r_*)\otimes d$ opposite $B_i,B_j$.
2. This gives four terms plus the five row terms for the identity pairing of dimension nine. The four displayed pairs must be dual to the four independent exterior $B$ vectors. Enumerate every such set $F$ of four simple pairs in the two directions. The five interior $B$ vectors annihilate $F$. The five interior pairs on column zero must span the annihilator of the four exterior $B$ vectors.
3. In each triple the two old $C$ factors become $C_i+y,C_j+y$ and the new one is $y$. The column zero of $y$ is the fixed $d$, leaving six free bits. Set $r_i=r_*+\alpha_i$ with $\alpha_i$ fixed by $F$. The bilinear terms in $r_*,y$ cancel. There are now 36 free row bits and 12 free column bits. Equate the last two columns after testing $B$ against each member of $F$. This is a binary linear system with 72 equations. The target uses the three forms $e_{0j}+p_{0j}e_{11}$, all annihilating $p$.
4. For every solution form the residual $B$-flattening, which must have dimension five and project bijectively onto its column-zero image. Test every simple element there for a simple preimage, then try every independent basis of five such elements. The corresponding interior $B$ factors are uniquely determined. Check the resulting tensor directly.
5. Test all 21 distinguished products of every completed list by the [point restoration criterion](README.md#exact-test-of-the-final-direction). Both [Python](tanscan.py) and [Rust](tan.rs) give zero hits.

The short enumeration takes 73 grouped choices, 132 dual sets, and 21,667 and 17,897 exterior assignments at points 80 and 84. It gives 51 and 478 distinct quotient solutions, respectively. Repeating all 315 choices without grouping yields the same sorted 529 records, SHA-256 $\,\texttt{ee806b476d8b58f79d965f8868e8d12275a00b340081bd2812c15feb2a1440eb}$. This rules out five for a collision, without any restriction on the other products.

## A six-row family for the full tensor

Assume exactly six first factors in the row and project all 17 exterior pairs by the row. Their span has dimension 16. Independence would leave column zero to the six row terms. Dimension 15 would give an optimal list with two duplicates by slot 410 and at most eight $B$ directions in total. Now impose the extra hypothesis that **the 16-dimensional span contains the paired span of an optimal rectangular list**. It need not contain the original 15 pairs as members of the exterior list.

[Rowspace enumeration](rowspace.py) reduces every one of the $63\cdot511$ simple pairs modulo each optimal span. The exterior set is drawn from the original fifteen and one nonzero coset. It has no duplicate since a single duplicate would exhaust the one relation and give at most seven $B$ directions in total. Try every subset of size 17 spanning dimension 16, keep relations using at least three $B$ directions and solve for the $C$ coefficients. This leaves 96 and 53 sets. The sole relation allows adding one arbitrary nine-bit $y$ along its support. Its column zero $d$ must be nonzero. Adding multiples of column zero to the other columns is an available shear on $C$ with an inverse shear on $A$. This reduces 448 choices to 112.

Restricting column zero to the annihilator of $d$ leaves a $B$-flattening of rank six. The six interior $B$ factors must therefore span the matrices $B$ with $Bd=0$. Evaluating the top-row equations by $B\mapsto Bd$ fixes three affine systems in the 17 unknown top-row coordinates, one system per coordinate. [rowext.py](rowext.py) enumerates all solutions. The remaining flattening maps bijectively to the dimension-six image on the restricted column zero. Test all $7\cdot3$ simple directions of that image, recover all bases, and check every resulting full tensor. The two runs give 63,372 and 22,554 lists up to permutation in the chosen coordinates, none with a $W$ triple. These are counts after the indicated normalizations, not counts of all orbits. This final family does not cover a 16-dimensional span containing no optimal rectangular span.

