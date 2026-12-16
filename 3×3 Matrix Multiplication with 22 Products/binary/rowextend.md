# The entire rank-16 row extension family

All statements here concern $\mathbb F_2$. Take the first mode in trace order, let $V$ be the three-dimensional space of matrices supported on the top row, and write
$$
 E=\left\langle (A_i\bmod V)\otimes B_i:1\le i\le23\right\rangle.
$$

**Theorem.** In a binary expansion as $W$ and twenty ordinary terms, if $\dim E=16$ then $E$ cannot contain the paired span of an optimal fifteen-product decomposition after deleting that row. This holds for every row by a change of coordinates. Rotations of the trace tensor and the transpose exchanging two factors give the corresponding statements in the other modes and for columns, with the pairing transported as well.

The [rank-15 classification](rows.md) and the [row lemma](fourpairs.md) give $\dim E\ge16$. If a row contains five factors then eighteen are exterior. The three coefficient vectors on column zero of $C$ on the exterior indices are relations on those eighteen pairs. They span at least two dimensions. Otherwise restriction of that column to a two-space annihilating the exterior contributions would require a flattening of rank six from just five terms. Hence $\dim E=16$. A [four-occurrence line](fourpairs.md) in the row likewise forces dimension sixteen. The theorem leaves open the case that the paired span contains no optimum.

## Reducing to distinct exterior pairs

A simple point is a nonzero tensor of rank one in the paired space. Two nonzero exterior pairs that agree have the same $B$ and first factors $u,v$ with $u+v\in V$. Use the identity
$$
 u\otimes B\otimes c+v\otimes B\otimes d
 =(u+v)\otimes B\otimes c+v\otimes B\otimes(c+d).
 \tag{1}
$$
The new list has the same span $E$ and one more row term. No product can vanish by minimality. Each $B$ occurs at most twice by the point bound, so these moves have disjoint supports. The reduced list still has length 23 but need no longer display the original $W$. It has $n$ distinct exterior paired points and $m=23-n$ row terms. The [six-factor bound](rows.md) for arbitrary lists gives $n\ge17$. We undo all possible moves at the end.

Let $S\subset E$ be a paired span of an optimum after deletion. By the rank-15 classification we need only two choices for $S$ up to symmetry. The rectangular row and column actions on the surviving rows, the adjoining dimension-three space and the third physical space all extend to the full tensor while fixing the deleted row space. The [input checker](rect.py) uses those actions directly. The simple points of $S$ are its original fifteen. Since $E/S$ has dimension one, the remaining simple points must all be in a single nonzero coset of $S$. [rowsets.py](rowsets.py) sorts every one of the $63\cdot511$ possible simple points by this coset. For each nonzero coset of size at least two, take all subsets of the union with the original fifteen of every size $n\ge17$. The largest union has size 21.

Require span dimension sixteen. Write $\delta_\alpha$ for a basis of the $k=n-16$ relations. The support of these relations is the set of positions where at least one relation is nonzero. Let $H$ be the span of the corresponding $B_i$. In the tensor restricted to column zero of $C$, all exterior terms outside this support vanish. The $B$-flattening there is the nine-dimensional identity on matrix entries, so
$$
 \dim H\ge 9-m=n-14.
$$

| Optimum | Size 17 | Size 18 | Size 19 | Size 20 | Size 21 | Passing at 17 | Passing at 18 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 6,003 | 888 | 228 | 39 | 3 | 96 | 69 |
| 1 | 5,491 | 541 | 97 | 13 | 1 | 53 | 23 |

The five size columns count subsets spanning dimension sixteen. None at size 19 or above passes. At size 17, 137 sets have $\dim H=3$ and twelve have $\dim H=4$. At size 18 all 92 have $\dim H=4$.

## Projection on column zero

Solve the quotient equations for one set of coefficients $C_i^0$, zero on column zero. Write $r_i$ for the unknown top row of $A_i$. The general coefficients and their free directions are
$$
 C_i=C_i^0+\sum_{\alpha=1}^k\delta_{\alpha i}y_\alpha,\qquad
 d_\alpha=y_\alpha e_0,\qquad
 E_{\alpha j}=\sum_i\delta_{\alpha i}r_{ij} B_i.
$$
Identify each $B$ with a $3\times3$ matrix. Under the above identification of the flattening with the identity, its exterior part is the operator
$$
 P(B)=\sum_{\alpha,j}(Bd_\alpha)_j\, E_{\alpha j}.
$$
Its image is in $H$. Its rank is at least $9-m$. When $k=1$ its rank is at most three and when $k=2$ it is at most four by $\dim H=4$. Consequently the two parts $P$ and $I-P$ have complementary ranks and are projections. Indeed their images sum to the full space and their dimensions sum to nine. Thus $P$ is the identity on its image $H'$ and kills all interior $B$ factors, which must span the image of $I-P$.

Try every $(9-m)$-space $H'\subseteq H$ and every independent tuple of $d_\alpha$. Dependence would leave $P$ of rank less than $9-m$. The map $B\mapsto(Bd_\alpha)_\alpha$ is surjective, and is injective on $H'$. All choices of $P$ are obtained by extending its inverse on the image of $H'$ to a linear map on the whole $3k$-space. This is unique for $k=1$ and gives $2^8$ possibilities for $k=2$. In particular the images $E_{\alpha j}$ of the standard vectors in the $3k$-space are now known.

Use a basis of $H'$ and let $\ell$ run over the coordinate functionals of $P$ in that basis. Primes denote deletion of column zero. The equations on the unknowns are linear,
$$
 \sum_i\delta_{\alpha i}r_{ij} B_i=E_{\alpha j},\qquad
 \sum_i r_{ij}\ell(B_i)C_i^{0\prime}
       =\sum_\alpha\ell(E_{\alpha j})y_\alpha'.
$$
The second equality follows by applying $\ell$ to the missing top row on the other two columns of $C$, which gives zero for the target and all interior products. A shear adding column zero of $C$ to either other column, with the inverse change on $A$, preserves the projected list. Hence normalize the two bits of $y_1'$ at a nonzero coordinate of $d_1$ to zero. These are two simultaneous changes on all the $y_\alpha$, not two changes per relation.

## Two checks

[rowrestore.rs](rowrestore.rs) performs the projection enumeration and solves one binary system on the three top-row coordinates together. For $n=18$ it finds no consistent systems. For $n=17$ it restores every exterior assignment and computes the remaining $B$-flattening as a space of $3\times9$ matrices of dimension six. It has rank at least six on column zero and at most six since all coordinates of the exterior projection annihilate it. Test all nonzero elements for simplicity, select every basis of six such elements and invert that basis to obtain the interior $B$ factors.

For each resulting list, pair each interior term with an exterior one sharing its $B$ factor, if present. Independently apply (1) backwards on each subset of these disjoint pairs. This includes the original list before reduction, up to symmetry and permutation. Check the full tensor on all coefficients and test for $W$, including the three crossed choices at a repeated factor.

| Optimum | $n$ | Projections | Consistent | Exterior assignments | Full lists | Including inverse moves | W hits |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 17 | 300 | 300 | 41,568 | 63,372 | 146,868 | 0 |
| 0 | 18 | 423,936 | 0 | 0 | 0 | 0 | 0 |
| 1 | 17 | 124 | 124 | 55,040 | 22,554 | 48,898 | 0 |
| 1 | 18 | 141,312 | 0 | 0 | 0 | 0 | 0 |

The counts include equivalent choices. The [Python cross-check](rowaudit.py) constructs the projections differently at $n=18$. It completes the image of $H$ in the six-space to a basis, and maps the last two vectors to arbitrary members of $H$. It then permits the two free last-column arrays to vary separately for each top-row position. Already this relaxation fails. Position zero gives the first obstruction 500,584 times, position one 56,088 times, and position two 8,576 times. For $n=17$ the cross-check starts from the independent [six-row restoration](rowspace.py), then makes all inverse moves, transposes the last factor to output convention, checks all coefficients and uses the [direct triple checker](../catalogue.py). It gives the same counts.

## Replay

Use Python with assertions enabled and Rust edition 2021. The first command includes the independent rectangular classification. The second computes all the extension steps and both checks in a temporary subfolder. Omitting the optional cross-check runs the shorter projection test. The [record](proofs/rowrestore.json) contains hashes and expected counts.

~~~
python -B rowcert.py
python -B rowrestore.py --cross
~~~

