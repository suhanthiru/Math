# Row deletion at paired dimension sixteen

All tensors here are over $\mathbb F_2$ and use trace order. As in [the row extension argument](rowextend.md), put
$$
 V=\{e_0r^{\mathsf T}:r\in\mathbb F_2^3\},\qquad
 E=\langle (A_i\bmod V)\otimes B_i:1\le i\le 23\rangle .
$$
A simple basis of $E$ is a basis of products $A\otimes B$, with $A$ now a two-by-three matrix.

**Theorem.** If a W and twenty ordinary terms express the trace tensor and $\dim E=16$, then **every simple basis of $E$ uses at least three first matrices of rank two**. The basis may include simple points absent from the original list. The conclusion holds in each rotated mode and in the transposed version with the pairing exchanged. It applies whenever a row space contains five full terms or a line in the row contains four, by [the dimension argument](rowextend.md).

## Which paired spaces have to be tested

A simple basis of $E$ expresses the rectangular quotient by expanding every last-mode contraction in that basis. The [split identity](split16.md) forces at least two rank-two first matrices. Suppose equality holds in some basis. The two full image blocks of the split identity and the fourteen remaining directions give the normal forms and direct-sum subspaces $D_v$ of that analysis. This time there is no assumption of distinctness modulo a line. [split16.py](split16.py) runs with the upper limit on the label dimension set to nine, which imposes no restriction since every corresponding second-factor space lies in dimension nine. This gives the same 2,776 records as in the line calculation. In particular the low simple points of $E$ lie in the indicated $D_v$. The proof is by basis exchange. A low point with a nonzero coefficient on either high member would give a basis with only one high member.

Use the [row moves](rowextend.md) to combine identical nonzero exterior pairs into one exterior product and a product in $V$. These moves are disjoint because a second factor occurs at most twice in a full length-23 list. We recover all choices of inverse moves at the end. Let $n$ be the number of distinct remaining exterior pairs, $k=n-16$ and $m=23-n=7-k$. The ordinary row bound of six implies $n\ge17$. For a basis $\delta_1,\ldots,\delta_k$ of their relations let $H$ be the span of the second factors at positions in the union of their supports. The identity on column zero forces $\dim H\ge9-m=k+2$.

There are two cases.

1. If the reduced list has two high points, every basis chosen from it contains them. Use that basis for normalization. [splitrows.py](splitrows.py) takes all spanning sets of low points in the respective $D_v$ and checks the support bound. Even before filtering there are at most 22 points available, including the high pair.
2. The reduced list can have additional high points, and then it need not use the reference high pair. For each of the 63 possible nonzero first matrices, [splitextra.py](splitextra.py) obtains the simple points by linear elimination. Among the 2,776 records, 2,096 have two high points, 648 have three, 31 have four and one has five. [extrarows.py](extrarows.py) tries all subsets with at least three high points, total size from 17 through 23 and span dimension sixteen. It tests the same support bound.

Normalize by invertible transformations of the three indices of sizes two, three and three. These all extend to the original trace tensor fixing $V$ as a space. For each retained set the Python code solves for a particular list of coefficients $C_i^0$ with column zero equal to zero. The Rust code verifies the six projected slices, the span rank, the relation masks and their support space. No surviving set in either case has $n>21$.

## Restoring the row without assuming a projection

Write $r_i$ for the missing row of $A_i$, and set
$$
 C_i=C_i^0+\sum_{\alpha=1}^{k}\delta_{\alpha i}y_\alpha,
 \qquad d_\alpha=y_\alpha e_0 .
$$
As a map on the nine-dimensional space of $B$ matrices, the part of the column-zero identity supplied by the exterior terms is
$$
 P(B)=\sum_{\alpha,i,j}\delta_{\alpha i}r_{ij}(B d_\alpha)_j B_i .
$$
We only require that $I-P$ have image in the span of the $m$ interior second factors. Take $g=k+2$ independent functionals $\ell_l$ annihilating that span. Then $\ell_lP=\ell_l$. Restriction to $H$ is injective on their span since $P$ has image in $H$. Choose the $\ell_l$ so that $\psi_l=\ell_l|_H$ form a reduced basis. For each such choice put
$$
 \phi_{l\alpha j}=\sum_{i:\delta_{\alpha i}=1}r_{ij}\psi_l(B_i).
$$
Then we must have
$$
 \ell_l(B)=\sum_{\alpha,j}\phi_{l\alpha j}(Bd_\alpha)_j.
 \tag{1}
$$
In particular $3\dim\langle d_\alpha\rangle\ge g$. For $k=1,2,3,4,5$ this permits respectively 7, 42, 462, 3,990 and 26,040 ordered tuples, including dependent tuples when allowed. Reject a tuple if the restrictions of the coordinate functionals $(Bd_\alpha)_j$ to $H$ have rank below $g$.

[Row restoration](rowgeneral.rs) proceeds by two linear systems. First impose (1) on $H$, substituting the definition of $\phi$. Eliminate the row variables while retaining the corresponding images in the $\phi$ coordinates. Enumerate every vector of this affine image. For each vector, (1) specifies the $\ell_l$ on all nine coordinates. In the second system impose the definition of $\phi$ again, together with
$$
 \sum_i r_{ij}\ell_l(B_i)C_i^{0\prime}=
 \sum_\alpha\phi_{l\alpha j}y_\alpha' .
$$
Primes delete column zero. The second equation is the vanishing of the other two columns at the missing row after applying $\ell_l$. As in [the projection case](rowextend.md), two simultaneous shears normalize two bits at a nonzero entry of the first nonzero $d_\alpha$. The code explicitly verifies the restriction $\ell_l|_H$ and the mask convention for every basis of $H$.

For each solution discard vanishing exterior terms. Form the residual in $V\otimes B\otimes C$ and take its nine slices on $B$. In every instance their span has dimension exactly $m$, checked by an assertion. A shorter span would require additional treatment. At equality the interior first and third pairs must be a simple basis of that span. Enumerate all such bases, solve for the unique second factors, restore the possible inverse moves and test for the crossed triple. The complete list of reconstructed decompositions is checked again in Python using the output convention and direct coefficient parity.

## Counts and replay

| High points in reduced set | $n$ | Exterior sets | Full completions before inverse moves | Full lists tested, including inverse moves |
|---|---:|---:|---:|---:|
|2|17|472|5,142|15,380|
|2|18|6,495|33,022|61,584|
|2|19|1,514|1,327|2,231|
|2|20|170|0|0|
|2|21|7|0|0|
|3 or more|17|243|23,593|61,771|
|3 or more|18|1,464|5,327|13,027|
|3 or more|19|311|244|318|
|3 or more|20|34|0|0|
|3 or more|21|1|0|0|

These are enumerated lists, allowing equivalent outputs. None of the 154,311 tests found a W. For sets with two high points and $\dim H=k+2$ at $n=17,18$, the separate projection implementation gives the same counts. The two [main](proofs/splitwide.json) and [additional](proofs/extra.json) records include input and output digests and per-stage counts. Both scripts regenerate the lists and recompile from source.

~~~
python -B widecert.py
python -B extracert.py
~~~

This proof leaves open paired spaces of dimension sixteen whose simple bases all contain at least three high points. For higher dimensions the split identity alone gives a different bound.

