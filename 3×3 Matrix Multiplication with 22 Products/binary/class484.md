# Excluding one unrestricted direction class over the binary field

All vector spaces and ranks in this file are over $\mathbb F_2$. The factors of
$\sum_{ijk}e_{ij}\otimes e_{jk}\otimes e_{ki}$ are in **trace order**.
A $3\times3$ array uses bit $3i+j$ for entry $(i,j)$, starting at zero.
The output weights in the parent folder have their last factor transposed.
A point is a nonzero 9-bit word. A projective line consists of the three
nonzero members of a two-dimensional vector space.

## Result

Let $U$ be the line spanned by 10 and 19, so its third point is 25. It is
class 484 in the binary quotient table. The certificate in this folder gives

$$R(T\bmod U)=21.$$

Here and below the lower bound uses the imported binary subspace inequalities.
The upper bound [upper484.json](upper484.json) is standalone. Apply the last two
factors to every pair of matrix units and compare the resulting first vector
with the target modulo $U$. This is exactly 81 checks in [control.py](control.py).
The witness came from a rank-23 scheme with two terms killed by projection.
[upper.py](upper.py) records the coordinate changes and the zero-based index
in the hash-checked catalogue used by the parent project.

A binary collision means
$$T=x b c+a y c+a b z+\sum_{i=1}^{20}u_i v_i w_i$$
where juxtaposition in this formula is outer product. The central vectors
$a,b,c$ are nonzero and $x,y,z$ are respectively independent of them.
A dependent pair would make the special part cost at most two ordinary
products, contrary to the published binary rank 23. Project away
$\langle a,x\rangle$. All three special terms disappear. This forces a
decomposition of the quotient with at most 20 products. Therefore the
line cannot be of class 484, in any of the three modes. This is an exclusion
for completely arbitrary other factors. A second consequence is that in
any length-23 binary decomposition at most two first factors, counting
multiplicities, can be in a class-484 line.

## Inputs to the lower bound

For any $S$ let $R(S)$ denote the rank of $T$ modulo $S$ in its first factor.
We use $R(U)\ge20$ and lower bounds for superspaces from
[Tomar's class table](https://github.com/tejasvi/rank333-f2/blob/main/lean/RT/K3eD_Cls.lean).
The [definitions](https://github.com/tejasvi/rank333-f2/blob/main/lean/RT/Defs.lean)
and [unconditional table lemma](https://github.com/tejasvi/rank333-f2/blob/main/lean/HC/T_K3eD_Cls.lean)
describe the format and the dependencies on earlier results. See also
[Tomar, §§2–3, 7](https://arxiv.org/html/2610.11823v3) and
[Tomar, Rousseau and Rudich](https://arxiv.org/html/2612.19539v1).
The numeric input [classes.tsv](classes.tsv) uses slots 0 through 495 only.
For each slot take 96 bits of the hexadecimal integer CL, least significant
slot first. Read the low 4 bits as the dimension $k$, then 5 bits as the
lower bound and $k$ successive 9-bit words as a basis of $S^\perp$.
Each line of the text file contains the slot number, bound and these words.
No special closure rows, distinctness condition or length-22 type exclusions
enter this calculation. The full-space slot 495 is unused here.
The search and this certificate are native computations, without a claim of
Lean formalization or priority.

## Exhausting the first factors

In a length-20 solution on the quotient, no factor is zero by $R(U)\ge20$.
For $S\supseteq U$ any product whose first factor belongs to $S/U$ vanishes
on further projection. Its multiplicity therefore contributes to the bound
$$\sum_{p\in(S/U)\setminus 0} n_p\le20-\operatorname{lb}(S).$$
[space.rs](space.rs) generates the left and right invertible matrix actions,
with optional transpose, on the **dual** subspace representatives. The dual
actions are also of this form. Row reduction gives unique subspace keys.
There are exactly 29,212 subspaces of the 7-dimensional quotient. The code
checks this count and agreement on overlaps. Dropping an inequality can
only enlarge the search. In particular, after the point bounds, it is safe
to retain only inequalities that are not redundant for the remaining slots.

The point bounds leave 43 cosets, each with a rank-one representative. The
three cosets represented by $1,2,3$ have capacity two and the other 40 have
capacity one. Write the list as three groups.

* $D$ consists of 16 representatives using the bottom right entry.
* $E$ consists of 24 more representatives using the last row or column.
* $H$ consists of the three cosets supported inside the top-left square.
  Two bits per coset encode counts 0, 1, 2 by the masks 0, 1, 3.

At least three terms are from $D$ by contracting against $e_{33}$, of slice
rank three. At most five terms are from $H$ by a superspace bound of 15
covering all three cosets. The code checks this containment.
The 576 stabilizer maps of $U$ preserve the three groups.
[line484.rs](line484.rs) takes the minimum mask for $D$, then the minimum
mask for $E$ under its stabilizer and finally the minimum allowed mask for
$H$ under the remaining stabilizer. This is legitimate because each step acts
on an invariant block. There are 249 initial masks for $D$ and the sum of
their orbit sizes is $2^{16}-1-16-120$.

For a dual vector $f\in U^\perp$ the slice has rank $3\operatorname{rk} f$,
so that many terms must be active. Partition the 128 dual vectors by their
restrictions to $H$. Each of the four groups has size 32. A nonzero
restriction activates exactly two of the three cosets. For each group take
the maximum nonnegative deficit after counting $D$ and $E$. The zero group's
deficit must be zero. Each other deficit is bounded by the sum of the
two corresponding counts, and their sum by twice the size of $H$.
[enumerate.rs](enumerate.rs) tests all allowed choices and applies the
other retained bounds. There are 195,055,327 symmetry representatives
after the individual slice tests and 13,227,365 after the remaining
subspace tests. The latter represent 7,590,251,046 profiles before symmetry.

## Completing each profile

For every dual vector maintain its residual $M$ as a $9\times9$ binary
matrix, together with the number $n$ of active unassigned products.
Initially column $(k,i)$ has entries $f_{ij}$ in rows $(j,k)$.
For an active product $v w^\top$, update $M$ to $M+v w^\top$
and reduce $n$ by one. An extension always needs $\operatorname{rk} M\le n$.
Write $r=\operatorname{rk} M$. The exact single-term filters are as follows.

* When $r=n$, require $v$ in the column space, $w$ in the row space and
  $w^\top q=1$ for a solution of $Mq=v$.
* When $r=n-1$, require $v$ in the column space or $w$ in the row space.
* When $r\le n-2$, no filter is required.

To see the first two rules, reduce $M$ to a rank-$r$ identity with zero
padding. A component outside both spaces increases rank by one. A component
outside just one leaves rank unchanged. Inside both spaces the determinant
lemma on the rank-$r$ block gives a drop precisely for $w^\top q=1$.
The value is independent of the preimage when $w$ is in the row space.
The bound $r\le9$ makes all tests unnecessary when $n\ge10$.
The implementation retains the residual even then.

There is a common symmetry $v\mapsto vG$, $w\mapsto G^{-1}w$ on the **matrix**
factors. It preserves every initial slice. [solve.rs](solve.rs) enumerates
2,079 initial pair orbits and verifies their total size is $511^2$.
[complete.rs](complete.rs) assigns an unassigned factor, branches over all
pairs passing the filters up to the remaining stabilizer and recurses.
A group element fixing every earlier pair preserves the partial assignment.
Every completed solution would therefore reach a leaf, where every residual
is zero. [knownpath.rs](knownpath.rs) follows the 21-product positive control
through these same choices and checks rank updates independently on 250,000
test perturbations.

## Reproduction

Run from this folder, with Rust and Python 3.10+ and assertions enabled.

~~~powershell
python -B control.py
python -B cert484.py
python -B cert484.py --replay --workers 4
~~~

The first two commands verify the upper identities and audit coverage.
The third rebuilds and exhaustively replays the lower bound. It needs
about 140 MB of temporary disk space in this folder. Rust's default
host target and CPU vector instructions may affect time.
[certificate484](certificate484/) records the batch counts, order-sensitive
64-bit search digests and deferred profile masks. A digest alone is not
evidence of exhaustion. The verifier regenerates the branches. The first pass
stopped after 1,024 nodes per tree and deferred 887 profiles. All 887 trees
finished on the second pass. Counting only completed trees gives 75,205,332
nodes and no solution. Worker scheduling does not affect the sorted records.

