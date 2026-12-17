# A sharp split test after deleting a row

**Theorem over $\mathbb F_2$.** Suppose a binary collision exists. Fix a line $L$ through its first center in a row space $V$, and suppose four first factors lie in $L$. After projecting all first factors modulo $V$, at least **three** of the resulting $2\times3$ matrices have matrix rank two. In particular at least three exterior factors are high modulo $L$. Rotate and transpose for the other versions. The theorem also applies to an ordinary length-23 list with exactly four factors in $L$ and nineteen distinct first factors modulo $L$ outside it.

This conclusion uses the general [four-occurrence pairing lemma](fourpairs.md). The collision assumption supplies the distinctness by the [five-occurrence plane bound](planes.md). The following calculation imposes no restrictions on proximity to known algorithms.

## An identity of size eighteen

Take $V$ to be the top row and $L$ the kernel there of the nonzero functional $r\mapsto r^{\mathsf T}t$. After deleting this row the three matrix shapes are $2\times3,\ 3\times3,\ 3\times2$. Use the notation
$$
 A:J\to I,\qquad B:K\to J,\qquad C:I\to K,\qquad
 (\dim I,\dim J,\dim K)=(2,3,3).
$$
Write $E$ for the span of the pairs $A_i\otimes B_i$ after row deletion. The pairing lemma gives $\dim E=16$. Any sixteen independent pairs among them give a length-16 rectangular decomposition by expanding the last-mode slices in that basis. In doing this the third factors can change.

Use the split flattening on $I\otimes\operatorname{Hom}(K,J)$, of dimension 18. The target is the identity. The operator of a product $A_i,B_i,C_i$ is
$$
 u\otimes D\longmapsto A_i D C_i u\otimes B_i .
$$
This is verified by inserting the matrix units of the trace tensor. Its rank is at most the matrix rank of $A_i$. Thus at least two first factors in every such basis have rank two.

Suppose exactly two exterior first factors have rank two after deletion. Denote them by indices 1 and 2. They must belong to **every** paired basis from the list. Splitting each into two rank-one maps gives eighteen rank-one operators adding to the identity. Their image generators form a basis and the corresponding functionals are dual. In particular
$$
 A_i B_j C_i=\delta_{ij}I_2\qquad (1\le i,j\le2).
 \tag{1}
$$
The two high factors have image blocks $I\otimes B_i$. A low factor with $A=uv^{\mathsf T}$ contributes $u\otimes B$, with dual functional $u'\otimes D\mapsto v^{\mathsf T}D C u'$. These linear algebra statements work over arbitrary fields whenever the stated dimension and two-high hypotheses hold.

## Normalizing the two blocks

By (1), $C_i$ is injective and $B_i$ has rank at least two. The equation with $j\ne i$ forces $B_j$ to have rank exactly two, with image containing $\ker A_i$, and forces $\ker B_j\subset\operatorname{im}C_i$. Indeed the two-space $\operatorname{im}C_i$ maps to a subspace of the line $\ker A_i$. The image of $B_i$ avoids $\ker A_i$, and $\operatorname{im}C_i$ avoids $\ker B_i$.

Choose coordinates of $J$ along $\ker A_1,\ker A_2,\operatorname{im}B_1\cap\operatorname{im}B_2$, in this order. Choose coordinates of $K$ along $\ker B_1,\ker B_2,\operatorname{im}C_1\cap\operatorname{im}C_2$. Both triples form bases by the preceding incidences. Use $A_1e_1,A_1e_2$ as basis of $I$, with coordinate indices of the three-spaces numbered from zero. Express matrices by their columns. Write $f,g$ for the two unit vectors of $I$. Over the binary field,
$$
\begin{aligned}
 A_1&=(0,f,g),& B_1&=(0,e_2+d e_1,e_1),\\
 A_2&=(z,0,w),& B_2&=(e_2+e e_0,0,e_0).
\end{aligned}
$$
Indeed $B_1 e_2$ and $B_2 e_2$ are constrained by the off-diagonal part of (1). The diagonal part uniquely determines $C_1,C_2$ on their specified images. This gives $2^2\cdot6=24$ choices from the bits $d,e$ and the ordered basis $z,w$. Coordinates change the row functional, so every $t\ne0$ is tried later.

## From subspaces to the paired span

Group the fourteen other basis positions by $u\ne0$. Within group $u$ the second factors span a subspace $S_u$ contained in
$$
 \{D:A_1 D C_1 u=A_2 D C_2 u=0\}.
$$
Their dimensions sum to fourteen. [split16.py](split16.py) generates all subspaces by reduced echelon form, requiring an 18-dimensional span together with the two blocks. For each $u$, invert the image basis to obtain the subspace of its dual functionals. This subspace is intrinsic to the group, since the other groups and the high blocks are fixed. It must have a basis of tensors $v\otimes C$. Enumerate all direct sums of subspaces with a fixed $v$ giving the dual group. Each such subspace has dimension at most two. Indeed the first factor $uv^{\mathsf T}$ has only two possible lifts modulo $L$ and the exterior first factors there are distinct. Taking the dual decomposition of $S_u$ gives the span of the $B$ factors for each label $(u,v)$.

For each $v$ write $D_v$ for the span of $u\otimes B$ over these labels. The $D_v$ are in direct sum by the split basis property. Every low exterior pair in the original list, including a nonbasis pair, must use $u\otimes B\in D_v$ for its own label $v$. Indeed a nonzero coefficient on a high pair would allow exchanging that pair out of the basis, impossible. Now factor the equation for this low pair as $v\otimes(u\otimes B)$ in the direct sum of the low spaces. Projection to each $D_{v'}$ forces every nonzero component to have $v'=v$.

| Stage | Choices |
|---|---:|
| Triples of subspaces of total dimension fourteen | 48,112 |
| Giving a split basis | 18,432 |
| Having enough simple dual functionals | 682 |
| Direct-sum choices at fixed labels | 5,368 |
| Distinct lists of $D_v$ per normalized pair of blocks, summed | 2,776 |

## Restoring one coordinate

Let $g_0$ count the products in $V$ outside $L$. Distinctness gives $g_0\in\{0,1\}$. There are $16+k$ exterior products outside $V$, where $k=3-g_0$. Their first factors modulo $L$ are obtained by adjoining a bit $\lambda$ to each of the sixteen-basis directions and to the $k$ extra positions. There are $k$ independent relations on the pairs modulo $V$. For any such relation $\delta$, put
$$
 F(\delta)=\sum_i\delta_i\lambda_i B_i,\qquad U_t=\{t q^{\mathsf T}:q\in K\}.
$$
The [pairing lemma](fourpairs.md) gives injectivity of $F$ and containment of its image in $U_t$. In fact the kernel of row deletion on the nineteen-dimensional paired span modulo $L$ is exactly this three-space in the new coordinate. A product in $V$ outside $L$, if present, completes the image of $F$ to $U_t$.

Let $H$ be the span of the second factors on the support of the relations. The only contributors on column zero of the full third factor are those positions and the $4+g_0$ products in $V$. That tensor has second-mode flattening rank nine. Thus $\dim H\ge 5-g_0=k+2$.

[splitline.py](splitline.py) enumerates for each $v$ one or zero nonzero allowed $B$ at each $(u,\lambda)$, requiring the span $D_v$ after deletion. Group by the image of $F$ and by the support span for that $v$. These signatures can be combined independently since all the relation spaces split by $v$ and the high pair positions have no relations. Only 22 combinations at fourteen choices of block data, paired spaces and $t$ remain. The following counts include all combinations with the required relation rank and injectivity into $U_t$, before the lower bound on $\dim H$.

| $k$ | $\dim H$ | Signatures |
|---:|---:|---:|
| 2 | 2 | 15,523 |
| 2 | 3 | 450 |
| 2 | 4 | 18 |
| 3 | 3 | 4,018 |
| 3 | 5 | 4 |

For each surviving combination, expand the choices of products and try both label bits for each high pair. Require
$$
 \sum_i\lambda_i (B_i\bmod U_t)\otimes C_i'=0.
$$
Here $C_i'$ are any third coefficients of the rectangular tensor after deleting column zero. Changing the coefficients by any relation does not affect the test by the containment of $F$. The condition follows from the zero top-row contribution on the remaining columns. [splitcheck.py](splitcheck.py) and [splitfinal.py](splitfinal.py) evaluate it via the split dual coordinates. At $k=3$ all 16,384 choices fail. At $k=2$ eight of 163,840 choices pass.

## Last obstruction and independent check

For these eight cases $\dim H=4$ and $4+g_0=5$. Restrict to column zero of the third factor, and identify the resulting second-mode flattening with the identity on $3\times3$ matrices. Its exterior part $P$ has image contained in $H$ and the complementary part has rank at most five. Hence the two images are complementary and $P$ is the identity on $H$. Column zero of the exterior coefficients is of the form $\sum_\alpha\delta_{\alpha i}d_\alpha$ for two basis relations $\delta_1,\delta_2$. Therefore $P(B)$ depends only on $B d_1,B d_2$. More explicitly, if $r_i^{\mathsf T}$ is the unknown top row,
$$
 P(B)=\sum_{i,\alpha}\delta_{\alpha i}(r_i^{\mathsf T} B d_\alpha)\,B_i .
$$
This requires $B\mapsto(Bd_1,Bd_2)$ injective on $H$. [rowrestore.rs](rowrestore.rs) finds zero admissible ordered direction pairs across all eight systems.

[splitaudit.py](splitaudit.py) takes only the 2,776 paired spaces. It checks their rectangular contractions directly in the original matrix-unit coordinates. It generates all lifts by a separate enumeration, obtains every relation by subsets and tests the six rectangular slices for membership in the enlarged nineteen-dimensional span. This gives the same counts. In each of the eight final cases, for every nonzero $b$ it finds a nonzero $a$ with $ab^{\mathsf T}\in H$. Taking $b$ perpendicular to both $d_1,d_2$ contradicts the required injectivity. This rules out exactly two rank-two products after row deletion.

## Replay

Run the [checker](splitcert.py) in this folder with Python assertions enabled and a Rust compiler. It regenerates the paired spaces, runs both calculations and compares the counts with the [record](proofs/split16.json). The initial paired-space classification is shared. The subsequent tests are independent.

~~~
python -B splitcert.py
~~~

