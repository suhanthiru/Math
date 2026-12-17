# What projecting away ordinary products forces

All finite computations here are over $\mathbb F_2$. The group and hyperplane tests concern decompositions of the projected tensor itself. They apply whether or not the projection contains a W center.

## A restricted cost

For any tensor $D$, let $\rho(D)$ be the least cost of a sum of ordinary products, each costing one, with the option of using a single W expression at cost two. We allow the W to degenerate. In that case it can already be expressed with at most two ordinary products. If $R$ denotes usual rank, then
$$
 R(D)-1\le\rho(D)\le R(D).
$$
The left endpoint is attained precisely when some minimum-length ordinary decomposition contains a W triple. Indeed expanding such a triple uses three terms, and compressing it costs two.

Suppose the original 23-term list expands a W and twenty ordinary products. For a first-mode subspace $U$ let $n(U)$ count the **ordinary** factors in $U$, and $N(U)$ count **all** 23 factors there. Then
$$
 n(U)\le22-\rho(T_U),\qquad N(U)\le23-R(T_U).
$$
The first inequality follows by projecting the entire W expression, even when some of its terms vanish. The two bounds count different lists.

**Result.** For the following [quotients](README.md), $\rho(T_U)=R(T_U)$ at the indicated values. The tabulated lower bounds and the exhibited ordinary optima fix the ranks. There is no catalogue hypothesis.

| Slots | Ordinary and restricted cost |
|---|---:|
| 87 | 11 |
| 248, 249, 268 | 14 |
| 410 | 15 |
| 411, 413, 414, 416, 427, 428, 432 | 17 |
| 481, 482, 483 | 19 |

In particular **at most five ordinary factors lie in any three-dimensional subspace**. For 410 use the stronger full [row bound](rows.md), and for all other types besides the seven listed the ordinary quotient bound is already at least 18.

More generally the following are upper bounds, with no claim of attainability. The row for $N$ uses only the results on this page, [four occurrences on a line](README.md), the [four- and five-space theorem](blockcross.md) and the row theorem. For three-spaces **through a center** see [the separate restoration argument](planes.md).

| Dimension | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $n$ | 0 | 2 | 4 | 5 | 8 | 11 | 13 | 16 | 19 | 20 |
| $N$ | 0 | 2 | 4 | 6 | 8 | 11 | 14 | 17 | 20 | 23 |

## Testing the optima

Group terms with the same first factor $p$. In an optimum their paired sum $M_p=BC^{\mathsf T}$ has rank equal to the group size $m$. The columns of $B,C$ are independent. Otherwise the group would use fewer than $m$ products. For $q=b\otimes c$ with $b=Bu$, $c=Cv$ nonzero in these two supports define the pairing $v^{\mathsf T}u$. It is unchanged on changing the basis of $B$ and applying the inverse transpose to $C$.

An optimum has a W after such basis changes precisely when two distinct groups $p,t$ admit the same $q$, with pairing zero at $p$ and one at $t$. At $t$ a pairing of one allows including $b,c$ as a matched basis vector and dual vector. At $p$ a pairing of zero puts the vectors at two different positions of a basis and its dual. This gives $p\otimes b\otimes z+p\otimes y\otimes c+t\otimes b\otimes c$. Conversely the W expression itself has those positions. This proof works over any field with the displayed normalized W.

[projectw.rs](projectw.rs) implements the test. In the following table a crossed trial is a choice of $p,u,v$ with $u,v\ne0$ and $v^{\mathsf T}u=0$. The search tests every other group as $t$. All trials fail. The direct-sum result at 268 follows from 87 by the [splitting lemma](blockcross.md) since W terms sharing factors cannot straddle the two disjoint blocks.

| Slot | Lists or grouped representatives | Crossed trials |
|---|---:|---:|
| 87 | 801 | 7,533 |
| 248 | 1,298,515 | 25,664,418 |
| 249 | 117 | 999 |
| 410 | 2 | 0 |
| 414 | 22,428 | 593,568 |
| 416 | 87,182 | 2,245,884 |
| 427 | 18,081 | 296,325 |
| 428 | 197 | 9,576 |
| 432 | 190,308 | 2,966,877 |
| 481 | 1,053 | 11,340 |
| 482 | 162 | 1,944 |
| 483 | 316 | 1,836 |

For 411 and 413 start with the [complete classification of paired spaces](leaves.md) in the first and second factors. Use the second factor as the group label. Work separately in each component of a paired space. Indeed the three pairs in W are $a\otimes b$, $x\otimes b$ and $a\otimes y$. All three belong to one component, because two points sharing one factor have simple sum. Each entire group at $b$ or $y$ is in that component as well. Enumerate the component bases in reduced form at repeated second factors. The test allows every change of basis in each equal-factor group. The third coefficients in this component are independent of how any other component is expanded.

| Slot | Paired spaces | Components needing testing | Component bases | Crossed trials |
|---|---:|---:|---:|---:|
| 411 | 48,761 | 54,131 | 15,171,180 | 39,666,978 |
| 413 | 55,256 | 63,648 | 6,576,938 | 6,650,739 |

### Independent hyperplane test

[hyperw.rs](hyperw.rs) uses no component decomposition, basis search or grouped test. For each supplied paired space $S$ of dimension 17 it scans all $2^{17}-1$ nonzero vectors for simple points. The span $D$ of the third-mode contractions has dimension nine. If a W occurs in a minimum list spanning $S$, the functional on its paired basis that is one at $u=x\otimes b$ and $v=a\otimes y$, and zero elsewhere, vanishes on $D$. The hyperplane $H$ of this functional contains $q=a\otimes b$ and fourteen other simple basis points. Its simple points have span of dimension exactly fifteen. Dimension sixteen would express the projected tensor in sixteen products.

There are only 255 possible hyperplanes through $D$. For a candidate with fifteen-dimensional simple span, require that $q$ lie inside and both $u,v$ outside. Finally $u+v$ must be independent of the simple span. This criterion is also sufficient. Choose a simple basis of the fifteen-space including $q$, adjoin $u,v$, and use these seventeen points as basis. The functional forces the third coefficients on $u,v$ to be equal. Minimality forces the resulting W to be nondegenerate.

| Slot | Simple points summed over spaces | Spaces with any crossed triple | Hyperplanes checked | With simple span of dimension 15 | Compatible triples |
|---|---:|---:|---:|---:|---:|
| 411 | 1,264,621 | 46,812 | 11,937,060 | 205,405 | 0 |
| 413 | 1,339,840 | 27,783 | 7,084,665 | 124,920 | 0 |

Both searches close only the projected minimum-length case. The [six-occurrence restoration](planes.md) addresses the separate case in which W is lost under projection by a plane through the center.


## Six-space bound for the twenty ordinary factors

Only types 18, 19, 21, 22, 26 and 42 have a lower bound as small as nine. To see that $n\le13$ it suffices to exclude a minimum list of the form W plus six ordinary terms, since projection of fourteen ordinary terms would leave at most that much. In each case the maximum of the second and third flattening ranks is nine except at 19 and 22. A W has flattening rank at most two in every mode, so the other four types are immediate.

[dimensions.py](dimensions.py) computes these dimensions by taking the span of the physical rows and columns of the first-mode dual subspace, then multiplying by three. At type 22, in the three-dimensional quotient, it enumerates every nonzero $a$ and every nonzero coset of $x$ modulo $a$, and the multisets of six nonzero ordinary factors. For each of the seven nonzero dual vectors $f$ the necessary inequality is
$$
 3\operatorname{rank}f\le 
 \#\{i:f(A_i)=1\}
 +\begin{cases}2& f(a)=1,\\ f(x)& f(a)=0.\end{cases}
$$
None passes. Changing $x$ by $a$ changes no right-hand side. The same test leaves 682 choices at type 19, which needs an additional argument.

### Type 19, three entries in a two-by-two block

The dual space is spanned by the physical entries $22,21,12$ with zero-based indexing. Use the basis $H,X,Y$ for those three coordinates of the quotient. In row and column orders chosen separately the three target slices are
$$
 M_X=\begin{pmatrix}I&0\\0&0\end{pmatrix},\quad
 M_Y=\begin{pmatrix}0&0\\0&I\end{pmatrix},\quad
 M_H=\begin{pmatrix}0&0\\I&0\end{pmatrix},
$$
with blocks of size three. An optimum uses only their six-dimensional second and third supports.

If $a=X+Y$, contraction by $X^*+Y^*$ kills $a$ and gives rank six, while $H^*$ gives rank three. The quotient by $a$ has dual pencil with basis $H^*,X^*+Y^*$ and third slice of rank six as well. The three ranks total fifteen. Each product is active on two of the three forms, so seven products cannot suffice after projecting by $a$.

If $a=X$ or $Y$, projecting away that coordinate shrinks one of the two physical supports by three. Suppose there are $m$ factors equal to $a$. In the $9-m$ remaining products, pair the projected first factor with the factor on the side whose support does not shrink. These pairs span at least six dimensions by the pencil rank. The coefficients of the missing three coordinates on the opposite side are relations on these pairs, so the span of their projections there has dimension at most $3-m$. The $m$ terms at $a$ have to supply the remaining $m$ dimensions. They cannot share a factor on that side with an exterior term, as W requires.

All remaining centers are equivalent to $H$. Indeed shearing the first row block by the second in the coefficient vector space, sending the first block into itself plus the second, changes $M_X$ to $M_X+M_H$ and fixes $M_Y,M_H$. The corresponding change of first variables sends $H$ to $H+X$. The analogous column operation adds $Y$ instead. Thus take $a=H$.

After projection by $H$, the two diagonal blocks must be represented in at most seven terms, including the transverse pair $q=b\otimes c$. To restore the lower-left block $I$, the available matrices are linear combinations of the surviving pairs, the tangent $b\otimes z+y\otimes c$, and any ordinary products originally at $H$. Count the nonzero first projections of types $X,Y,X+Y$ by $n_X,n_Y,n_D$. The sum of the two diagonal slices is the identity of size six, so $n_X+n_Y\ge6$.

If $n_X+n_Y+n_D=6$, the two diagonal parts have exactly three products each. They have no lower-left component. The projected $q$ lies in a diagonal block, so the tangent contributes rank at most one in the lower-left block. At most one ordinary product at $H$ contributes one more. This is insufficient.

For seven nonzero products there is no ordinary term at $H$. We use a small observation. If all the lower-left parts of the seven simple matrices are supported in one common left line or one common right line, then even adding the tangent gives rank at most two there. For instance, in the left-line case, if the lower component of $b$ belongs to the line then only $y\otimes c$ is unrestricted. Otherwise the left-block component of $c$ vanishes because $q$ is among the seven matrices, and only $b\otimes z$ contributes.

* If $n_D=0$, one diagonal block uses three terms and the other four. In the group of four the dimensions of the left and right supports sum to at most seven, by the matrix rank inequality on the product of the two factor matrices. Each support contains the corresponding three-space of the diagonal block, so on either side there is at most one extra direction. This gives the common-line condition.
* If $n_D=1$, denote its pair by $Z$. The two other groups sum to $P=M_X+Z$ and $Q=M_Y+Z$. Since $P+Q=I$ and the representations use six terms altogether, these are complementary projections and those representations are minimal. The idempotence $P^2=P$ forces $Z$ to be supported entirely in one block. For $Z=uv^{\mathsf T}$, the equation is $(M_Xu)v^{\mathsf T}+u(v^{\mathsf T}M_X)=(1+v^{\mathsf T}u)uv^{\mathsf T}$. Projecting away $u$ or $v$ shows both are eigenvectors of $M_X$ on their respective sides. This is also checked on all $63^2$ nonzero pairs in [dimensions.py](dimensions.py).
* For $Z$ in a diagonal block, that block loses one rank and the other group gains one left and one right direction. Minimality of both groups implies the common-line condition. For $Z$ in the upper-right block the lower-left parts are zero.
* Finally let $Z$ be in the lower-left block with nonzero factors $u,v$. Each product of $P$ has right side supported in the first block, nonzero top part on the left and lower left-vector part in the line of $u$. Each product of $Q$ has left side in the second block, nonzero second component on the right and first right-vector part in the line of $v$. If $q=Z$, all contributions to the lower-left block are in $u\otimes F^3+F^3\otimes v$, of rank at most two. If $q$ is from $P$, the zero upper-right block in $M_H$ forces the second right-vector part of $z$ in the tangent to be zero. The zero lower-right block then forces every coefficient on $Q$ to vanish because its three projections there give an independent decomposition of $I$. Only the line of $u$ and one more simple term remain in the lower-left block. The case $q$ from $Q$ follows by transposition and interchanging the two blocks.

This excludes W in a length-nine optimum at 19 and finishes the six-space calculation.


## Codimension two and the exceptional hyperplane

For a seven-space, the only lower bounds below nine are the two pencils of rank six at slots 4 and 6. Both have some flattening of rank six, so $n\le16$. Suppose $n=16$. Only four ordinary products remain and the projected W must contribute rank two in that flattening.

At 4 the other support is a single physical row or column of dimension three. The product terms projecting to the six-dimensional side must be independent, except for the forced repeated vector at the W center. If the first factors of the projected W are independent in their two directions, pairing the first mode with that six-dimensional side gives **seven** independent pairs. Indeed there are six independent vectors there, and at the repeated one the two first directions are independent. Thus every surviving term has its opposite factor in the three-dimensional row or column, impossible by the row bound. If the projected W directions are dependent, take the transverse first factor in the seven-space by adding the center when necessary, and compensate in another direction of W. A center projecting to zero would contribute only one term and is impossible. There are then six optimal products with opposite factors in the same row or column, still impossible.

At 6 the two slice forms $f,g$ give two disjoint diagonal identity blocks of size three. Their sum has rank six, so all four ordinary products are active on $f+g$ and $(f+g)(a)=1$. Interchange $f,g$ to take $f(a)=1,g(a)=0$. The rank-six equality implies that the six left vectors, $b,y$ and the four ordinary ones, form a basis of the left support. The analogous statement holds for $c,z$ and the right vectors. In these bases consider $T(g)T(f+g)^{-1}$ on the left support. It is an idempotent since the original slices are complementary blocks. If $g(x)=1$ the W contribution to this operator has a nonzero square-zero block, since its matrices on the two W positions would be
$$
 \begin{pmatrix}1&0\\0&0\end{pmatrix}
 \quad\text{and}\quad
 \begin{pmatrix}\epsilon&1\\1&0\end{pmatrix}
$$
on $g$ and $f+g$. This contradicts idempotence. Hence $g(x)=0$. The $g$ slice has three ordinary products and the $f$ slice has just one. The three nonzero forms in this pencil have ordinary weights $1,3,4$.

A hyperplane containing at least eighteen ordinary products will be called exceptional here. Its form has matrix rank one, by the slice inequality $3\operatorname{rank}f\le20-n(\ker f)+2$. There is **at most one** exceptional hyperplane per mode. Two distinct such forms would give at least sixteen common ordinary factors in their seven-space of zeros. The preceding argument forces weights $1,3,4$ there and therefore excludes two weights at most two. The same inequality gives $n\le19$ in any hyperplane.

An exceptional form also forces a neighboring center of matrix rank one. If $f(a)=0$, both ordinary terms and the single surviving W product are needed to reach matrix rank three. Their left and right supports are those of the physical rank-one slice, each in a row or column. Thus both $b,c$ have rank one. If $f(a)=1$, choose the transverse representative with $f(x)=0$. The rank-three slice is a sum of at most four products including $y\otimes c$ and $b\otimes z$. The two support dimensions of this list sum to at most seven, since the product of its factor matrices has rank three. Each dimension is at least three. Hence one equals three and its center is a rank-one matrix. With just one active ordinary term both dimensions are three.

### Two disjoint bases

In a mode with **no exceptional hyperplane**, deleting any one of the twenty ordinary factors leaves a list of nineteen containing two disjoint bases. Indeed the preceding argument also gives $n\le15$ in dimension seven in this case. Every proper $d$-space thus contains at most $2d+1$ members even before deletion. This applies in particular when both neighboring centers have rank at least two. With an exceptional hyperplane the proof gives the same conclusion after deleting an index that leaves at least two positions outside every hyperplane and at least four outside every seven-space. It gives no unconditional deletion claim.

For completeness, the needed linear packing argument is as follows. Choose two disjoint independent sublists of the nineteen, maximizing their combined size. Start from all unused positions. From a position $e$ outside one of the two sublists, one can finish at that sublist if $e$ lies outside its span. Otherwise draw arrows from $e$ to every position with nonzero coefficient in its unique expression in that sublist. A shortest path to a finish permits inserting the start by a sequence of exchanges, which would contradict maximality. Explicitly, in each sublist retain all positions untouched by the path and replace the removed ones with their predecessors. The coefficient matrix on the removed coordinates is triangular with nonzero diagonal, since an arrow to a later removed position would shorten the path. The finishing vector is outside the original span where it is inserted. The resulting sublists are disjoint and independent.

Thus every reachable position is spanned by the reachable vectors of each sublist. Let their common span have dimension $d$. Each sublist has exactly $d$ reachable positions and every unused position is reachable. If the combined size were below eighteen there would be at least two unused positions, giving at least $2d+2$ entries in that span, impossible. This proves the claim.

## Replay

Use the input classifications from [the binary search](README.md), [the row analysis](rows.md), [the grouped plane analysis](planes.md) and [the two remaining planes](leaves.md). For 411 and 413 only the paired-space generation is needed here. The following commands check the smaller calculations and the digests and then regenerate the projected tests from those inputs.

~~~
python -B dimensions.py
python -B blockcross.py
python -B projectwc.py
python -B projectwc.py --replay
~~~

The [transcript](proofs/projectw.json) records the input hashes, group sizes and hyperplane counts. This is a statement about minimal projected lists. It does not classify their nonminimal extensions in the full tensor.

