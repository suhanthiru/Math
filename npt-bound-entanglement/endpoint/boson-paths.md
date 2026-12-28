# Rational tensor coordinates for the symmetric four-copy certificate

This note specifies the linear algebra in exact_paths.py and
verify_boson4.py. The data supplied to the verifier are plain integer
matrices with a common positive denominator. No numerical solver or
numerical identification of a null space occurs in verification.

## 1. Elementary spaces and bases

Use $V=\mathbb C^d$ for $d=3,2$. Label a unitary-group irreducible
by a weakly decreasing integer row $l$ of length d. Its dimension is
$$
 d_l=\prod_{i<j}\frac{l_i-l_j+j-i}{j-i}.
$$
An elementary step of sign + tensors by V and adds one box,
$l\to u=l+e_i$. A step of sign − tensors by $\bar V$ and subtracts
one box. Only decreasing rows are retained. These are the fundamental
Pieri rules and the dual rule. Coordinates use a fixed indexing base
within each formula.

First describe orthonormal paths. For each positive step use an
isometric intertwiner $J^{lu}:V_u\to V_l\otimes V$ with components
$J^{lu}_a:V_u\to V_l$. Use Young's orthogonal form, with positive
off-diagonal entry for an adjacent swap of two additions. Determinant
shifts cause no change in this convention. One can add the same large
integer to every entry of every row in the finite computation and use
the ordinary polynomial Young branching system, then strip off the
common determinant. The choice of embeddings follows by restricting
the Young tableau path basis to a fixed prefix. For the ordinary
adjacent-transposition formula see
[Gelfand–Tsetlin basis for partially transposed permutations, Eq. (28)](https://arxiv.org/pdf/2310.02252#page=9).
We spell out the reversal and mixed-sign operations to fix the
conventions independently of basis choices for mixed tensors.

For the reverse step $u\to l$ take components
$\sqrt{d_l/d_u}(J^{lu}_a)^*$. They define an isometry because
$\sum_a J^{lu}_a(J^{lu}_a)^*=(d_u/d_l)I_l$ by equivariance and trace.
Composing the embeddings along paths from zero gives orthogonal
irreducible copies. For two successive steps of signs $s,t\in\{1,-1\}$
and rows $l,u,v$, let i and j be the changed coordinates in order.

* If $s=t$, the swap has diagonal
  $a=1/[s(u_j-j-l_i+i)]$. The only possible other entry is
  $\sqrt{1-a^2}$ to the path through $l+v-u$. If $|a|=1$ this
  entry is absent. The negative-negative case is the reversed
  positive-positive rule, since the two reversed normalization factors
  telescope and are independent of the intermediate row.
* If $s\ne t$ and $l\ne v$, the path changes to the one through
  $l+v-u$, with coefficient 1.
* If $s\ne t$ and $l=v$, each allowed new intermediate row
  $w=l+t e_k$ has coefficient
  $$
                \frac{\sqrt{d_ud_w}}{d_l[1+s(l_i-i-l_k+k)]}.       \tag{1}
  $$

To check the last two rules take $s=1,t=-1$ and compare paths
through u and w. At fixed physical indices a,b, after interchanging
the factors their component matrices are
$$
 \sqrt{d_v/d_u}\,J^{lu}_a(J^{vu}_b)^*,\qquad
 \sqrt{d_w/d_l}\,(J^{wl}_b)^*J^{wv}_a .
$$
Take their Hilbert–Schmidt pairing, sum over a,b and divide by
$d_v$. Cyclically moving the final factor under the trace yields
$\sqrt{d_ud_w/(d_l d_v)}$ times the ordinary positive-positive
swap entry between the paths $w,l,u$ and $w,v,u$.
For $l=v$ its diagonal is as in (1). Otherwise the ordinary entry
is positive and the original intertwiner spaces are each one
dimensional, so the coefficient is 1. The reverse mixed case is
the transpose.

## 2. Rational scaling and symmetric powers

Scale each elementary isometry on $l\to u=l+s e_i$ by the positive
square root of
$$
 h(l,u)=\prod_{s(j-i)<0}\frac{b_j}{b_j-1},\qquad
 b_j=s(l_j-j-l_i+i).
$$
Thus a path has squared scale equal to the product of its edge
weights. This convention has two useful consequences.

1. For a positive step, $h(u,l)=h(l,u)d_u/d_l$ by the dimension
   formula. So the scaled reverse components are exactly the
   adjoints of the scaled forward components.
2. To change a swap entry from input path $l,u,v$ to output
   $l,w,v$, multiply its orthonormal value by
   $\sqrt{h(l,u)h(u,v)/(h(l,w)h(w,v))}$.
   The verifier uses integer square roots on rational numerators and
   denominators, checking equality on every root. It preserves the
   sign of (1), including a negative denominator.

A step of size $r>0$ tensors with $\operatorname{Sym}^r V$ and
uses a horizontal strip of r boxes by Pieri. A negative step reverses
such a strip. In each elementary path block between its endpoints
the needed vector is the common $+1$ eigenvector of all adjacent
swaps within that strip. Its multiplicity is one. Normalize its
lexicographically first path coefficient to one. In the code, if a
scaled swap sends that path to a times itself plus b times its
neighbor, the neighbor coefficient is the current coefficient times
$b/(1+a)$, from the neighbor row of the eigenvector equation.
All strip paths are connected by the admissible adjacent exchanges,
also checked in the code. Orthogonality of the elementary paths gives
the squared scale $h(l,r,v)$ by summing each squared coefficient
times the elementary path weight.

Reversal of an entire strip again gives componentwise adjoints. In
the increasing direction the lexicographically first path adds boxes
from the bottom row upward. The first reverse path removes them from
the top down. Thus the two distinguished elementary paths reverse
each other. Reversal preserves the symmetric conditions and the
distinguished coefficient. For a path p of strips write $h_p$ for
the product of their squared scales and $D_p$ for its scaled
embedding, with $D_p^*D_q=\delta_{pq}h_p I$ at a common endpoint.

To exchange two symmetric factors expand both strips into elementary
paths, interchange all their elementary legs by adjacent swaps and
read the coefficient on each distinguished output path. This is
exact because the result is symmetric inside both new factors. The
routine fused verifies the weighted isometry for each small matrix.
The routine arrange composes these swaps to reorder slots, with a
permutation listing the old positions in the new order.

## 3. Invariant matrices, positivity and partial transposition

For fixed slot types the invariant operators have expansions
$$
                  X=\sum_{l,p,q} X^l_{pq}\,D_p D_q^*.             \tag{2}
$$
Here p and q end at l. The coefficient matrices $X^l$ are
positive semidefinite exactly when X is, since their normalized
multiplicity matrices are obtained by congruence with
$\operatorname{diag}(\sqrt{h_p})$. The identity has diagonal
coefficients $1/h_p$. A reordering acting by M on paths sends the
coefficients to $M X^l M^*$. For the independent physical and label
groups take tensor products throughout. A block is indexed by a pair
of terminal rows $(l,m)$ and its coordinates by pairs of paths.
The functions compose and view interconvert these blocks with a
rectangle whose rows are the physical pairs of paths and whose
columns are the label pairs.

Partial transposition in the standard basis interchanges ket and
bra legs at specified slots. To implement this in (2), list ket
legs in order and bra legs in reverse order with reversed signs.
The vectorization of $D_pD_q^*$ in this order is precisely the
embedding along the closed path consisting of p followed by q
in reverse. Indeed each reversed component is the adjoint by
Section 2, so summing the shared irrep index gives the matrix
product in (2). All embeddings may be taken real, or conjugate
bases can be used on the bra legs. No additional dimension
multiplier occurs in this convention. Swapping legs now uses
exactly the same symmetric-strip exchanges as before, on eight
legs instead of four. Group the positive ket legs first with
their relative order preserved, and then the negative ones
in their original relative order. Keep the bra legs in the
corresponding reversed order. The verifier's pt with back=True
uses the inverse reordering to carry a supplied positive
coefficient matrix back to the untransposed chart. The physical
and qubit legs must undergo the same reordering.

## 4. The objective

First put the two tested registers in positions 0,1. A single
physical register is $S^n=\operatorname{Sym}^n\mathbb C^3$, with
$n=4$ in the certificate. The compression to $S^n\otimes S^n$
of $(I-F/2)^{\otimes n}$ is scalar on each terminal row
$(2n-j,j,0)$ by Pieri and invariance. Its value is
$$
  w_j=\sum_{s=0}^n\binom ns(-1/2)^s
      \sum_{h=0}^j(-1)^h\binom jh
      \frac{\binom sh\binom{n-s}{j-h}}{\binom nh\binom n{j-h}}.    \tag{3}
$$
Use the highest vector with coherent polynomial
$x_0^{n-j}y_0^{n-j}(x_0y_1-x_1y_0)^j$.
Its coefficient on a pair of basis words with h ones in the
first and $j-h$ in the second is
$(-1)^h\binom jh/[\binom nh\binom n{j-h}]$.
Evaluate the output at h equal to zero, averaging over the second
word or equivalently averaging the s swapped positions. The ratio
of the new coefficient to the original gives the inner sum. This
also proves (3) directly for every n. For $n=4$ the five values
are $1/16,3/16,1/2,9/8,31/16$. The qubit swap has values $1,-1$
for the two two-step paths. The full tested operator is their
product. The diagonal coefficients use the reciprocal squared
path scales in Section 3. Reorder back to test slots 2 and 3.

## 5. Vanishing terms and symmetric projection

To multiply the first three physical slots by an identity on the
fourth, extend each pair of paths ending at l by the same step
to u and divide the coefficient by $h(l,n,u)$. This is just
the resolution of the identity in $V_l\otimes S^n$. To take
a normalized partial trace over that slot, ignore terms whose
previous endpoints are unequal by equivariance. Otherwise multiply
the coefficient by $h(l,n,u)d_u/(d_l\dim S^n)$ and sum over final
steps. This follows by tracing the identity component. The qubit
rule has $d=2,n=1$.

The gauge data are an integer coefficient array on three physical
and four qubit slots. Tensor with identity on the last physical
slot and subtract the projection onto identity on the last qubit
slot, using its normalized partial trace just given. Take the
Hermitian part and move that last slot to position zero. The
result has zero expectation on $a\otimes a\otimes a\otimes b$
when $\operatorname{Tr}_{S^n}|a\rangle\langle a|=I_2/2$.
The code calls this operation iso_blocks.

Finally average permutations of the first three simultaneous
physical and qubit factors. The resulting projector acts on both
sides of the residual operator. In coefficient coordinates this
is $X\mapsto P X P^T$ for the average P of the six path matrices.
Orthogonality of P in bare coordinates is unnecessary here.

For each rational block the verifier clears positive denominators.
For a symmetric integer matrix of rank r, the pivot columns given
by row reduction are independent. Their principal submatrix is
nonsingular. Indeed write the matrix as $U H U^T$ with U of
full column rank r and H nonsingular. The selected rows of U
are independent. Thus a positive definite principal submatrix
on these indices implies positive semidefiniteness of the whole
matrix by congruence. The verifier checks its leading principal
minors with exact determinants. For a supplied factor $M Y M^T$
only Y needs a positive definiteness check.
