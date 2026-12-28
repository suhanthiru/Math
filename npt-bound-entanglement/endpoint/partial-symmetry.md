# Removing an alternating pair or a symmetry mismatch

28 December 2026. These are local operator identities at the qutrit
Werner endpoint. They allow unrestricted extra sites under a lower-copy
hypothesis. They do not require that the vectors on the two groups of sites
factor. The four-copy application uses the known one- and two-copy bounds.

Let $H=\mathbb C^3$, $S_m=\operatorname{Sym}^m H$ with projector
$\Pi_m$, and $D=\wedge^2 H$ with projector $P_-$.
Let $B=I-|\Omega\rangle\langle\Omega|/2$,
$\Omega=\sum_{j=0}^2|jj\rangle$. Use $q_n(C)=\langle\operatorname{vec}
C,B^{\otimes n}\operatorname{vec}C\rangle$ after grouping sites in pairs
and $\operatorname{vec}(xy^*)=x\otimes\bar y$.
Let EP(k) mean $q_k\ge0$ at rank at most two. EP(0) is automatic.

## Results

All projections below are extended by identity on unnamed sites.
In all cases C is complex of rank at most two. The roles of its two
sides may be exchanged, and one may first choose common orthonormal
bases separately at each site.

* Assume EP(k). If $P_- C=C$ on any pair among $k+2$ sites, then
  $q_{k+2}(C)\ge0$. The whole three-dimensional alternating subspace
  on the first side is allowed. The opposite side is unrestricted.
  In fact on $D\otimes H^{\otimes 2}$, the compression of
  $B^{\otimes 2}$ minus $I/4$ is separable.
* For $m=2,3$, assume EP(k) and $\Pi_m C=C$ on a group of m sites
  among $m+k$. Then
  $$
       q_{m+k}(C)\ \ge\ q_{m+k}(C\Pi_m).                            \tag{1}
  $$
  Thus the one-sided question is equivalent to the problem with **both**
  sides symmetric on that group. This does not prove the latter problem.
  In four copies a symmetric triple leaves a $30\times30$ matrix,
  with the fourth qutrit unrestricted, and a symmetric pair leaves
  a $54\times54$ matrix. The alternating pair result already gives
  nonnegativity in its entire class.

For the first result there is a residual bound. Express $\operatorname{vec}
C$ in orthonormal product bases of $D\otimes H^{\otimes2}$ on the
selected sites, with matrix coefficients $C_{ij}$ on the k others.
Then $q_{k+2}(C)\ge\frac14\sum_{i,j}q_k(C_{ij})$.
Alternating pairs on disjoint groups can be removed successively, on
either side per pair. This is also compatible with the arbitrary
two-dimensional support rule in [one-sided.md](one-sided.md).

## Why separability suffices

Compressing one party to $S_m$ makes $B^{\otimes m}$ commute
with every permutation on the other party. This follows from
simultaneous permutation invariance. Equivalently its coherent
entries are $G^{\otimes m}$, where
$$
             s=u^*v,\qquad G=sI-\bar u v^T/2,
$$
between $u^{\otimes m}$ and $v^{\otimes m}$. Thus the two terms
with $\Pi_m$ and $I-\Pi_m$ on that other party are orthogonal
for the form. It suffices for (1) to prove separability of the latter
compression across parties. Indeed a separable positive operator is a
sum of product projectors, with positive weights. Contract a rank-two
vector against each of the corresponding product vectors. Each
remaining vector has Schmidt rank at most two and is tested by
$B^{\otimes k}$. This proves the claim by EP(k). Integrals of
product projectors are allowed by closedness of this finite-dimensional
cone. The same reasoning gives the residual bound and the claim about
disjoint pairs since other support restrictions survive the contractions.

## Two sites

Identify $D$ with H by the real isometry $J e_i=(e_j\otimes e_l-
e_l\otimes e_j)/\sqrt2$ for cyclic $i,j,l$. Between $S_2$ and
the identified alternating side, the operator on $S_2\otimes H$
is
$$
 \begin{aligned}
 Y&=(\Pi_2\otimes I) P_{+,13}(\Pi_2\otimes I)\big|_{S_2\otimes H}\\
  &= I/4+3\Pi_3/4, \qquad P_{+,13}=(I+F_{13})/2.                 \tag{2}
 \end{aligned}
$$
Indeed $J^*(G\otimes G)J=s(sI+v\bar u^T)/2$ by taking minors, giving
the first line as in [symmetric-split.md](symmetric-split.md).
For the second line, compress the six permutation terms of $\Pi_3$
to the first two symmetric factors. The result is
$(I+2\Pi_2 F_{13}\Pi_2)/3$. The projector $\Pi_3$ is separable
since it is ten times the Haar average of the product projectors of
$z^{\otimes2}\otimes z$ for unit z. This proves (1) for m=2.

When both sides are alternating, the corresponding operator is $3I/4$.
To see this first transpose the second party, replacing B by
$I-F/2$, with F the swap. The one-particle reduction of $Ju$ for a
unit u is $(I-\bar u u^T)/2$. Against $Ju\otimes Jv$, each
one-particle swap therefore has expectation $(1+|u^*v|^2)/4$,
and their product has expectation $|u^*v|^2$. Expanding gives $3/4$.
Product projectors span the Hermitians, and the scalar operator remains
unchanged on reversing the transpose since J is real. If only one
side is alternating, the swap of the two sites acts by a scalar on it,
so the other side again splits into its two parity sectors. Applying
(2) with parties exchanged and using $3I/4$ on the remaining sector
proves the asserted separability after subtraction of $I/4$.

## Three sites

Let $R_{2,1}$ be the compression to $S_2\otimes H$ of one B between
the first and third systems and identity on the second. It has the
separable representation
$$
 R_{2,1}=\frac{15}{2}\int |z^{\otimes2}\rangle\langle z^{\otimes2}|
                  \otimes (I-|\bar z\rangle\langle\bar z|)\,dz,    \tag{3}
$$
with Haar probability measure on the complex unit sphere in H.
The first integral is $I/6$ on this space. The subtracted integral
is $\Pi_3^{\Gamma_3}/10$ restricted here. Transposing the compressed
identity for $\Pi_3$ above gives
$(I+2\Pi_2|\Omega\rangle\langle\Omega|_{13}\Pi_2)/3$, proving (3).

Now let $R$ be the compression to $S_3\otimes H^{\otimes3}$ of
$B^{\otimes3}$. Restrict the other party to an alternating pair of
its three sites, identifying the pair by J. On this restriction R is
the first-party compression of
$$
                     P_+\otimes R_{2,1}                            \tag{4}
$$
from $H\otimes S_2$ to $S_3$, where $P_+$ connects the first H
with the identified pair. The coherent entries are exactly
$s(sI+v\bar u^T)/2$ tensor G on both sides of this identity. Thus
(4) is separable by (3) and the Haar formula for $P_+=\Pi_2$.

Let $A_{ij}$ be the three alternating-pair projectors on the other
party and $W=\sum_{i<j} A_{ij}$. Their common kernel is $S_3$.
Because R commutes with each of them, with identities understood,
$$
 (I-\Pi_3)R(I-\Pi_3)
    = W^{-1/2}\left(\sum_{i<j} A_{ij}R A_{ij}\right)W^{-1/2},
$$
where the inverse is zero on the kernel. The terms are separable by
(4), and the outside factors act on only one party. This proves (1).
The argument does not require the three $A_{ij}$ to commute with
one another.

## Verification and scope

Run with Python and NumPy, assertions enabled.

    python -B check_partial_symmetry.py

This checks the local identities by integer matrix operations with
unnormalized symmetrizers and exterior isometry. The largest matrix
has dimension 729. The operator argument for the k remaining sites
uses EP(k) only. At $k=0$ a stronger all-m statement about symmetric
supports is in [symmetric-split.md](symmetric-split.md). Strictness
in (1) is not asserted with arbitrary extra sites, since even a
rank-one spectator at the selected sites can multiply a zero on the
others.
