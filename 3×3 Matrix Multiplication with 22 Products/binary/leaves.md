# A single surviving coordinate in a row

All finite calculations on this page are over $\mathbb F_2$. The reduction by a row applies over any field with the stated rank assumptions. We use trace order.

## Why two more planes can be treated by the rank-14 quotient

Let $e_0,e_1,e_2$ denote the coordinate columns and $e_{ij}=e_i e_j^{\mathsf T}$. Put
$$
 Z=\{e_0x^{\mathsf T}:x\in\mathbb F_2^3\}+\langle e_{10}\rangle,\quad
 Y_t=\{e_0x^{\mathsf T}:x^{\mathsf T}t=0\}+\langle e_{10}\rangle
$$
for $0\ne t\in\mathbb F_2^3$. Three choices with $t_0=0$ give type 411. Four with $t_0=1$ give type 413. Indeed invertible matrices fixing the row functional $e_0^{\mathsf T}$ are transitive on each set of choices. For $t=e_2$ the first basis of the plane is $1,2,8$. For $t=e_0$ the basis is $2,4,8$, which exchanges columns zero and two with the representative $1,2,32$.

The quotient by $Z$ is type 248. In the quotient by $Y_t$ one further coordinate $\lambda$ survives, namely the top row paired with $t$. Coordinates in the first factor are written in the order
$$
 \lambda,\quad A_{11},A_{12},A_{20},A_{21},A_{22}.
$$
Denote the unit in the first position by $p$. The rank lower bounds are 14 at $Z$ and 17 at $Y_t$. Projection by $p$ deletes the only surviving entry of that row.

### Lemma (arbitrary field)

Suppose a length-17 decomposition of this six-coordinate tensor is given and the five-coordinate tensor has rank at least 14. In the span of its seventeen paired first and second factors the kernel of deleting $p$ is precisely
$$
 p\otimes U_t,\qquad U_t=\{t u^{\mathsf T}:u\in\mathbb F^3\}.
$$
Indeed the three contractions by column zero of the last factor already span this space. The image has dimension at least 14. Otherwise a basis of its simple generators gives a shorter five-coordinate decomposition. Hence the paired space has dimension 17 and the image has dimension 14. This dimension argument also proves the rank lower bound of 17 from the bound 14. The same argument works with other dimensions whenever the newly adjoined leaf gives an entire subspace of slices, and the two rank bounds differ by its dimension.

Choose 14 of the products whose projected first and second pairs form a basis of the image. Write this projected basis as $A_i\otimes B_i$. Expanding the five-coordinate tensor in it gives unique coefficients $C_i^0$, necessarily zero on column zero. This is an optimal type-248 decomposition. Write $\epsilon_i$ for the bits in the deleted position on the chosen products.

For any original decomposition, the full paired space is exactly
$$
 S=\langle (A_i+\epsilon_i p)\otimes B_i : 1\le i\le14\rangle
       +p\otimes U_t .
$$
Here the $A_i$ have been lifted with $\lambda=0$. The necessary and sufficient constraint for $S$ to contain all last-mode contractions of the target is
$$
 \sum_i\epsilon_i (B_i\bmod U_t)\otimes C_i^0=0.
 \tag{1}
$$
Only the last two physical columns remain in this equation. Necessity follows by expressing those contractions in the displayed basis. For sufficiency expand $\sum_i\epsilon_i B_i\otimes C_i^0$ on the basis $t e_j^{\mathsf T}$ of $U_t$. Assign to the three leaf products the resulting three third factors with signs reversed and the column-zero units $e_{j0}$ adjoined. The two signs coincide in the binary field. The other fourteen third factors are $C_i^0$. These seventeen terms give the required six-coordinate tensor. This establishes a basis of the paired space for further calculations. The chosen fourteen original products need not retain their original third factors in this basis.

## Computing the spaces

The [rank-14 input](sixcert.py) has 1,298,515 lists of length 14. The generating search uses the quotient stabilizer. It cannot transpose the factors in the paired-space lemma, since $Z$ contains a whole row space and no whole column space. An outer transformation preserving $Z$ can exchange the $Y_t$ of a given type. This is why we try every $t$ for each normalized list.

[leafmap.rs](leafmap.rs) checks the type-248 equations. It computes the span of the $A_i\otimes B_i$ by binary elimination. For normalization it uses the two transformations of the lower rows fixing $e_1$, the 24 transformations of the middle index fixing $e_0^{\mathsf T}$ on the left, and the 168 inner transformations. All are genuine symmetries. The code compares the sorted list of all simple points in each span, which it computes by testing the $2^{14}-1$ nonzero sums. Their first-factor multiset is compared first. To minimize the first second-factor image one need only consider transformations attaining the smallest possible image in the first group. The actual transformations are applied to the entire list. Distinct simple bases of the same span are retained at this step.

For each resulting list and direction $t$, solve (1) by linear algebra. If $B_i\in U_t$, the bit $\epsilon_i$ makes no change to $S$ and may be fixed to zero. The shear that adds row two to row zero acts on the remaining bits by the mask $(e_2^{\mathsf T}A_i t)_i$. When $t_0=0$ the corresponding row-one shear is also permitted. In the other case it would move the missing coordinate $e_{10}$ out of $Y_t$. The search keeps one mask per orbit under the allowed shears. It also deduplicates the resulting paired spaces under these shears by direct row reduction. Every constructed representative is checked against all six slice equations, including after a shear.

| Stage | Count |
|---|---:|
| Distinct paired spaces at type 248 in the input coordinates | 41,184 |
| After normalization with the inner and outer groups | 10,397 |
| Distinct transformed simple bases | 686,853 |
| Type 411 masks before identifying equal spaces | 2,344,128 |
| Type 413 masks before identifying equal spaces | 2,988,603 |
| Resulting representatives for type 411 | 48,761 |
| Resulting representatives for type 413 | 55,256 |

These counts are for a specified algorithm. Completeness needs coverage by symmetries, so selecting noncanonical but equivalent representatives would only add work.

## Recovering bases of S

A different basis of simple products in $S$ can change the span $F$ of the seventeen second and third pairs, which affects the [plane lift](planes.md). It is therefore essential to let the basis vary again.

[leafpart.rs](leafpart.rs) computes all simple points of $S$. For each of the 63 nonzero first factors $u$, project the seventeen generators by $u$ in that factor. The kernel gives exactly $S\cap (u\otimes B)$ in coefficient coordinates. The sorted groups in the code have dimension at most three, checked on the input. The pair of lists giving the coefficients and the corresponding second factor is expanded in the same subset order. Recombining the input verifies both factors.

Join two positions of the stored basis whenever they occur together in a simple point. Each connected component spans disjoint basis coordinates. Every simple point lies within one such component. Thus every simple basis is a union of bases of the components, independently chosen. At any fixed second factor $b$, the chosen first factors form a basis of a subspace. We may put that basis in reduced echelon form. The inverse change on the third coefficients preserves the tensor and the paired span $F$. This uses only operations within a component, since two simple products sharing $b$ have simple sum and therefore belong to the same component.

[leafbasis.rs](leafbasis.rs) recursively chooses independent simple points in each component. The pivot bit in either of two first factors sharing $b$ must vanish in the other. Once a basis is complete, inverting the coordinate matrix gives its unique third coefficients. The implementation checks the six equations component by component. When the transverse product is exterior it is possible that a change of basis at $b$ moved its paired matrix. Its first factor may vary freely, so the needed information is the original $q=b\otimes c$. The search tries all nonzero $c$ in the span of the third coefficients at $b$, which certainly includes that original vector.

This gives 196,199,880 choices for 411 and 101,851,041 for 413. They may still include equivalent lists.

## Sharing the lift tests

[leafscan.rs](leafscan.rs) puts at most 64 spaces $F_i$ into one batch and uses their sum $J$ for the common rank-two search. It computes an independent basis of $J$ of dimension $d$ and, for each $F_i$, all $d-17$ independent linear checks for membership in $F_i$ on those coordinates. The checks are evaluated in parallel in the bits of a 64-bit word. A rank-two matrix returned from $T(r)+J$ carries the mask of **exactly** the spaces for which it belongs to $T(r)+F_i$. The same rule applies to a translated target in the second search. The masks for both choices must intersect. Rank-two fibers are obtained by imposing a kernel of codimension two on a fixed probe, as in the preceding plane tests.

[leaftrial.rs](leaftrial.rs) first tries the last equation in $J$ or, if a single bit remains, in the corresponding $F_i$. If the relaxed test passes it repeats the equation on each eligible $F_i$ separately. A candidate exterior pair must come from the same basis choice. [leafrun.rs](leafrun.rs) writes a line for every 64 input spaces and stops on any hit. Summaries count grouped fiber solutions as well as individual surviving basis choices.

## Results and replay

| Type | Bases | Batches | Rank-two first choices | Mixed second choices | Balanced second choices | Final tests | Exact successes |
|---|---:|---:|---:|---:|---:|---:|---:|
| [411](proofs/flat411.json) | 196,199,880 | 6,706,722 | 2,932,562 | 83,485 | 114,736 | 5,836,420 | 0 |
| [413](proofs/flat413.json) | 101,851,041 | 4,889,168 | 2,642,524 | 473,757 | 94,743 | 15,891,871 | 0 |

There were three positive results in the relaxation to the batch sum for type 411. Each failed in its own space. Type 413 had none. The final tests include 3,791,708 and 10,964,899 exterior choices, respectively. The complete block records have 762 and 864 rows. The original run for 411 used two segments with a boundary after 43,520 paired spaces. [join411.py](join411.py) checked the boundary and both empty hit files. Replay uses one continuous run for each type.

Use a Python interpreter with assertions and Rust edition 2021. The [checker](leafproof.py) tests all 104,017 representatives on matrix units, including paired rank, and compares the counters and hashes with the [classification record](proofs/leafall.json) and both run records above. The second command regenerates all the data, including the type-248 input. Omit the last option if that file was already obtained from the [rank-14 classification](sixcert.py). The separate [projected test](projected.md) also uses the classification.

~~~
python -B leafproof.py
python -B leafproof.py --replay --from-table
~~~

