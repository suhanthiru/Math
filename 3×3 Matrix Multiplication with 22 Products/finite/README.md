# Replaying the finite-field reduction

[Tomar, Rousseau and Rudich, Sections 2.2 and 5, especially Table 1](https://arxiv.org/html/2612.19539v1#S5)
report rank 23 for the full multiplication tensor over both $\mathbb F_2$
and $\mathbb Z$. [Tomar, Sections 2–7 and 9](https://arxiv.org/html/2610.11823v3)
gives the detailed binary proof. We independently recover the orbit counts
for the whole table and all **exact ranks in rows 7–9**. The rank-23
theorem and the other table rows are cited results. This is a small
recomputation, with no dependence on the authors' Lean code or data.

## Replay

From the project directory with Node.js 20+ and Python 3.10+ run

```powershell
python finite/replay.py
```

This command regenerates the three artifacts in memory, compares them
with the saved data, and independently checks the line coverage and
binary upper witnesses by direct group action and image counts. To view
each calculation separately run

```powershell
node finite/orbits.js
node finite/pencil.js
python finite/charzero.py
```

The output can be compared with [orbits.json](orbits.json),
[pencil.json](pencil.json) and [charzero.jsonl](charzero.jsonl),
respectively. The Python command reads the saved pencil list. Use the
default Python mode with assertions enabled. All programs use only
their standard libraries. Each 3 by 3 matrix has bit $3i+j$ for entry
$(i,j)$ with indices starting at zero. Larger matrices use a list of
row masks with the low bit in column zero.

## Why the binary search is finite

Write $S$ for a subspace of first-factor linear forms and $R_F(S)$
for the tensor rank over $F$ after restricting the first input to $S^\perp$.
For **every field**, a decomposition of length $r$ obeys

$$\#\{t:a_t\in S\}\le r-R_F(S).$$

The corresponding terms vanish on the restriction. For smaller quotient
problems the same argument counts first factors in cosets via superspaces
of $S$. This allows bounds to propagate in descending order of dimension.
The December proof uses symmetries acting by invertible left/right changes
of basis and transposition. Over the binary field there are only 511
nonzero factors and the group has $2\cdot168^2=56,448$ elements.

The authors sharpened bounds on 111 proper classes. Each one-dimensional
$S$ has $R_{\mathbb F_2}(S)=21$, forcing all 22 first factors of a
hypothetical length-22 binary algorithm to be distinct. Their search
enforced about 3.8 million subspace constraints. A split flattening gives
a second filter. In trace coordinates for the output, order rows by
$(i,jk)$ and columns by $(j,ki)$. The tensor becomes a permutation matrix
of size 27, with each nonzero term contributing rank $\operatorname{rank} a_t$.
Thus $\sum_t\operatorname{rank} a_t\ge27$ over any field.

In [Tomar §4](https://arxiv.org/html/2610.11823v3#S4), factoring this
permutation as $P=XY^\top$ gives an idempotent
$Y^\top P^{-1}X$ of rank 27. The complementary idempotent has rank
$\sum_t\operatorname{rank} a_t-27$. The pairwise block equations and
a binary compatibility search exclude eight rank-count triples, including
all those with equality at 27 for length 22. Orderly generation then
uses the first-factor symmetry group and splits by the number of rank-one
first factors into at most 12, exactly 13 and at least 14. The last case
has additional restrictions on specific orbits, including a cap of one
on the 441 lines through the model pair $e_{11},e_{12}+e_{21}$ up to
symmetry. A second exhaustive search attempts completion of surviving
sets with the other factors, pruning by ranks of restricted residuals.
The authors report kernel-checked Lean certificates in
[Theorem 5.1 and Sections 5.3–5.4](https://arxiv.org/html/2612.19539v1#S5)
and supply the [proof archive](https://doi.org/10.5281/zenodo.23304899).

The distinctness and orbit caps just described require the binary bounds
and the length-22 hypothesis. A binary length-23 decomposition can have
two copies of a factor. For example, if three terms have first factors
$a,a,a'$ with $a,a'$ independent, the point bound is tight and the line
$\langle a,a'\rangle$ must have quotient rank at most 20. The same is
true in each mode after permuting tensor factors with the appropriate
transposes. This necessary condition applies to the three-term reduction
of a colliding pair of simple tensors.

## The orbit calculation

[orbits.js](orbits.js) generates all binary $3\times3$ invertible matrices
by elimination and all 56,448 distinct transformations. Starting with
the zero subspace, it extends one representative of each orbit by every
single vector outside it. Every next-dimensional space has a hyperplane
equivalent to a representative already considered, proving coverage.
Reduced row echelon forms identify equal spans. Removing each entire orbit
from the candidates prevents duplicates. Stabilizer counts certify orbit
sizes, whose sums are checked against the Gaussian binomial coefficients.
Orthogonal complementation provides the larger dimensions because inverse
transposes of the group elements belong to the group.

| Dimension of $S$ | Number of spaces | Orbits |
|---|---:|---:|
| 0 or 9, each | 1 | 1 |
| 1 or 8, each | 511 | 3 |
| 2 or 7, each | 43,435 | 14 |
| 3 or 6, each | 788,035 | 68 |
| 4 or 5, each | 3,309,747 | 162 |
| **Total** | **8,283,458** | **496** |

For row 9 the only allowed input is zero, giving rank 0. In row 8
the input is a multiple of one matrix $A$. On the three columns of the
second input its action is three copies of $A$, giving rank exactly
$3\operatorname{rank}A$. The three binary orbits give 3, 6 and 9.

## Exact row 7 and characteristic-zero comparisons

For row 7, the first input is $xA+yB$. Grouping the second input and
output by columns gives a two-slice tensor with matrices $M=I_3\otimes A$
and $N=I_3\otimes B$. [pencil.js](pencil.js) independently partitions
the 43,435 binary two-spaces by a generator search, using a row swap,
a row cycle, a row addition, the corresponding column operations and
transpose. It proves both bounds for every orbit. [charzero.py](charzero.py)
takes the same two masks as ordinary 0/1 matrices over $\mathbb Q$ and
$\mathbb C$. The characteristic-zero columns refer only to these
individual pairs. The third binary point encoded by XOR plays no role
in those columns.

| $A$ | $B$ | Binary orbit size | $R_{\mathbb F_2}$ | $R_{\mathbb Q}$ | $R_{\mathbb C}$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 98 | 6 | 6 | 6 |
| 10 | 11 | 441 | 9 | 9 | 9 |
| 17 | 1 | 882 | 6 | 6 | 6 |
| 20 | 21 | 3,528 | 9 | 9 | 9 |
| 84 | 85 | 1,764 | 12 | 12 | 12 |
| 161 | 160 | 4,704 | 9 | 9 | 9 |
| 10 | 19 | 98 | 9 | 9 | 6 |
| 10 | 20 | 2,352 | 9 | 9 | 9 |
| 10 | 68 | 1,176 | 12 | 12 | 12 |
| 84 | 94 | 3,528 | 12 | 12 | 12 |
| 106 | 10 | 14,112 | 12 | 12 | 12 |
| 10 | 258 | 4,704 | 9 | 9 | 9 |
| 275 | 281 | 4,704 | 12 | 12 | 9 |
| 84 | 163 | 1,344 | 14 | 12 | 9 |

The binary multiplicities are $2,6,5,1$ for ranks $6,9,12,14$, as in
[Table 1 of the December paper](https://arxiv.org/html/2612.19539v1#S5.T1).

### How to audit the bounds

**Rank factorization.** For any $X$, decompose $X,M-X,N-X$ separately
as sums of rank-one matrices and multiply their terms by $x+y,x,y$,
respectively. This gives the stored upper certificates. Over $\mathbb F_2$,
these are the only nonzero coefficient pairs. Grouping terms by these
three pairs gives equality after minimizing the sum of the three ranks.
The sum of the ranks of $M,N,M+N$ is at most twice the binary tensor rank
because each term occurs in two of these contractions. For the last pair
all three are invertible, so the lower bound is $\lceil27/2\rceil=14$.
The stored 9 by 9 witness $X$ gives costs $4+5+5=14$. It was obtained by
finding a four-dimensional $Z$ for which $KZ$ and $(I+K)Z$ together have
dimension eight, with $K=M^{-1}N$. Take $X=MP$ for a projection onto $KZ$
annihilating $(I+K)Z$. Then $P$ and $K$ agree on $Z$.

**Substitution.** Let $h$ be the dimension of the sum of the two image
spaces and let $h_J$ be the same number after restricting the domain of
the matrices to a subspace $J$. Write $w_J$ for the dimension of the sum
of their row spaces after restriction. The rank is at least
$h-h_J+w_J$ over every field. Indeed the output vectors in a decomposition
span a space containing the joint image. Choose $h-h_J$ of them independent
modulo the restricted joint image. Projecting along their span kills that
many terms and preserves the restricted map up to an injection on its
image. After restriction, the remaining terms must span at least $w_J$
independent row forms. The scripts try coordinate subspaces. Taking zero
or the full domain recovers the two ordinary flattenings.

**Regular pencils.** The following elementary argument suffices here.
For background on two-slice rank see
[Sumi, Miyazaki and Sakata](https://arxiv.org/abs/0808.1167).
Delete common zero rows and columns, which preserves rank by projection
and inclusion. When the first slice is now invertible, normalize the pair
to $(I_n,K)$ by left multiplication. Over any field $F$ its rank is

$$n+\min\{\operatorname{rank}(K-D): D\text{ is diagonalizable over }F\}.$$

Indeed, write $I=\sum_i s_i u_i v_i^\top$ and
$K=\sum_i t_i u_i v_i^\top$ using $n+d$ common terms.
Choose a basis from the $u_i$ with $s_i\ne0$ and set
$Du_i=(t_i/s_i)u_i$ on those basis vectors. Subtracting $D I$ from $K$
leaves at most $d$ rank-one matrices. Conversely the eigenbasis of $D$
and its dual realize $(I,D)$ in $n$ terms. The remaining matrix $K-D$
costs its ordinary rank.

Two lower tests work for every such $D$.

1. With $L=K-\lambda I$ for $\lambda\in F$ and $E=\ker(K-D)$ we have
   $d\ge\operatorname{rank}L-\operatorname{rank}L^2$.
   In fact $L(E\cap\ker L^2)$ meets $E$ trivially. Any element of that
   intersection lies in both the image and the kernel of $D-\lambda I$,
   which are complementary. By rank-nullity,
   $\dim(E\cap\ker L^2)\le\dim\ker L$.
   Since $E$ has codimension at most $d$, this proves the test.
2. For any eigenvalue $\alpha$ outside $F$, the map $D-\alpha I$ is
   invertible over the extension. On the $\alpha$-eigenspace of $K$
   it agrees with $D-K$. Thus $d$ is at least that eigenspace dimension.

In the characteristic-zero check, $K,D$ in the certificate describe
a single block before tripling. The scripts verify eigenbasis dimensions
and rank differences exactly. Both lower tests scale by three for the
three repeated blocks regardless of whether an algorithm mixes columns.
For irreducible factors, equality of the characteristic polynomial with
the claimed polynomial is checked at $n+1$ points for a block of size $n$.
The factors are monic quadratics or cubics with constant $\pm1$ and no
root $\pm1$. They are separable in characteristic zero. The remaining
linear factors are distinct, so the block diagonalizes over $\mathbb C$.

### An explicit failure of field transfer

For $(A,B)=(84,163)$ one block normalizes to

$$K=\begin{pmatrix}0&1&0\\0&0&1\\1&1&0\end{pmatrix}.$$

Its characteristic polynomial $t^3-t-1$ is irreducible over $\mathbb Q$.
After tripling, the second lower test gives $9+3=12$ over $\mathbb Q$.
Replacing $K$ by $K-e_{31}$ in each block gives eigenvalues $-1,0,1$,
attaining 12. Over $\mathbb C$ the original $K$ already diagonalizes and
the rank is 9. Thus the corresponding seven-dimensional annihilator
allows at most 8, 10 or 13 terms by the capacity inequality at length 22,
depending on whether the coefficient field is $\mathbb F_2,\mathbb Q$
or $\mathbb C$. These are upper limits from this particular restriction.
They say nothing about attainability in a full matrix multiplication
algorithm. Reduction modulo 2 does preserve any decomposition whose
individual terms have integral factors at 2. For a term with a genuine
denominator at 2, its reduction alone is undefined.
