# A sharp trace-norm inequality and the positive four-qutrit zeros

28 December 2026. Computer-assisted proof with integer verification.

## 1. Result

Let $C\ne0$ be positive semidefinite of rank at most two on
$H=(\mathbb C^3)^{\otimes4}$. Write $s=\operatorname{Tr} C$,
$p=\operatorname{Tr} C^2$, $\delta=2p-s^2=(\sigma_1-\sigma_2)^2$
with a zero second singular value allowed, and
$$
 S_i=\sum_{|J|=i}\|\operatorname{Tr}_J C\|_F^2,\qquad
 q(t,C)=\sum_{i=0}^4(-t)^i S_i,\qquad t=-\alpha .
$$
Choose a unit purification $a\in H\otimes Q$, $Q=\mathbb C^2$,
of $C/s$. On three replicas let $A_i,S_i^{+}$ be the orthogonal
alternating and symmetric projectors at physical site $i$. Put
$$
 D(a)=\frac1{12}\sum_{i\ne j}
  \left\|A_i(I-A_j)\prod_{\ell\ne i,j}S_\ell^{+}\ a^{\otimes3}\right\|^2.
$$
Changing the purification by a qubit unitary does not change $D$.

**Theorem.** The endpoint satisfies
$$
                16 q(1/2,C)\ \ge\ \delta+s^2 D(a).                 \tag{1}
$$
Consequently, using the intermediate bounds of [graded-four.md](graded-four.md),
$$
 q(t,C)\ \ge\ (1-t)^3 (p-t s^2)+t^4s^2 D(a)
                         \qquad(0\le t\le1/2).                    \tag{2}
$$
The first term is sharp at every prescribed spectrum. Take a positive
operator with that spectrum at one site and tensor with pure projectors
at the other sites. The projectors contribute $(1-t)^3$ and $D=0$.
For $0<t<1/2$ these are exactly the cases of equality with the first
term, by the intermediate equality criterion. Multiplying $C$ by a
phase preserves the conclusions with $s=\|C\|_1$.

**All positive endpoint zeros.** Up to a positive scale, they are
$$
    C=\big(|u\rangle\langle u|+|\Theta u\rangle\langle\Theta u|\big)
                      \otimes |w\rangle\langle w| .               \tag{3}
$$
Here one chooses an odd number $m$ of active sites, hence $m=1$
or $3$, and a two-dimensional subspace at each. The vector $u$
is any unit vector on those qubits and $w$ is any unit vector on
the other physical sites. In orthonormal qubit coordinates
$\Theta=J^{\otimes m}\circ\mathrm{conjugation}$ with
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
In particular a spectator vector need not factor into single sites.
This classifies $q(1/2,C)=0$. Equality at a positive value of
$\delta$ in the bound $16q\ge\delta$ is a separate question.

For context, see [Mishra and Senthilkumar's trace-norm question, §9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1229),
[their four-copy results for Hermitian and common-plane inputs](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes/FOUR_COPY_THEOREMS.md),
and [Wu and Zou on the three-copy positive case](https://arxiv.org/pdf/2608.02647#page=10).
The positive result here leaves open four-copy nonnegativity for unrelated
range and co-range. No all-copy conclusion follows.

## 2. Exact proof of (1)

Scale to $s=1$. Take the mean $X$ of the projector of $a^{\otimes4}$
under independent Haar unitaries at all five factors applied simultaneously
in the four replicas. Average also over the physical sites and complex
conjugation. For a tuple $g$ of five permutations in the symmetric
group on four slots, write $V_g$ for the associated permutation
operator, sending contents of slot $j$ to $g_i(j)$ on factor $i$.
Write $F_i$ for the swap of slots zero and three at factor $i$.
The quantity $S_k$ equals
$$
     \sum_{|J|=k}\operatorname{Tr}\big(X F_Q\prod_{i\in J} F_i\big).
$$
In fact the swap evaluates the purity on $Q\cup J$, which is also
the purity of the complementary reduction of a pure state.
The unused slots contribute one. Similarly the expectation of
$A_1(I-A_2) S_3^+ S_4^+$ on slots zero through two gives $D(a)$,
by site averaging. The five local permutation kernels for that product
can be written as $V,6I-V,L,L,I_Q$ divided together by $6^4$.
Here $V,L$ are the signed and unsigned sums over permutations fixing
the fourth slot.

The checked linear identity, evaluated on such an $X$, is
$$
 6^4\big(14S_0-8S_1+4S_2-2S_3+S_4+1-D(a)\big)
    =\sum_b \operatorname{Tr}\big(Y_b W_b^T J_b^T G_b(X)J_b W_b\big).
                                                                    \tag{4}
$$
All $J_b$ are tensor products of five integer matrices, $W_b$
are integer matrices and $Y_b$ are positive definite rational
symmetric matrices. $G_b$ partially transposes the last zero,
one or two complete replica slots, allowing a reordering of slots.
All these matrices $G_b(X)$ are positive because the original
moment is a mixture of tensor products across replicas. Thus (4)
proves (1). There is no isometry or fixed-spectrum constraint in
this verification. In particular unequal singular values are allowed.

Here are details for reproducing the proof.

* Schur–Weyl duality puts $X$ in the span of the $V_g$. The
  symmetries of $X$ include arbitrary and independent simultaneous
  permutations of the four ket slots and the four bra slots. They
  also include permutation of sites and ordinary transpose since
  $X$ is real Hermitian. Hence sums of $V_g$ over these orbits
  span the required space. Linear dependencies between sums are
  harmless. The verifier first groups by the permutations of the
  first three slots on each side, site permutations and transpose.
  It finishes by setting the qubit permutation to identity via
  simultaneous right multiplication and grouping by simultaneous
  conjugation, inversion and site permutations. There are 683 final
  sums. Each tuple with its actual multiplicity contributes.
* The archive labels specify the local columns $J$, test $W$
  and cut. In the shared routines the words aaab, aaaB and aaAB
  encode cuts of size zero, one and two. The nominal letters all
  stand for $a$ here. Any reordering in the shared routine acts
  trivially before the cut, by the replica symmetries. The archive
  encodes the lower triangles of $Y$ row by row with a common
  denominator and sparse rational corrections. For a block of size
  $r$, the integer test for positive definiteness checks positivity
  of all coefficients of $\det(xI+\lfloor 2^{64}Y\rfloor-rI)$.
  Symmetry and real spectrum imply positive definiteness of the
  shifted floor. The entrywise rounding error has norm below $r$.
* To evaluate the identity on permutation sums, form $WYW^T$
  with denominators cleared and contract locally against the entries
  of $J_i^T G_b(V_h)J_i$. For the scalar terms use the local
  permutation Gram matrices. The four physical indices are stored
  as degree-four commuting monomials, accumulating the coefficients
  of every ordering. Local basis changes are polynomial substitutions
  evaluated by directional differentiation with the repeated-index
  factorials accounted for. The resulting common multiplier is $4!$.
  Apply the label map and sum over orbits. This gives zero exactly
  in all 683 positions, with 369 positive matrices, 2,678 triangle
  entries and denominator of 451 bits. The largest block has order 15.
  Independent modular diagnostics use all $24^5=7,962,624$ entries.

With Python, NumPy and python-flint, assertions enabled, run in the
directory of the unzipped files

    python -B verify_positive4.py positive4_plus.npz
    python -B audit_positive4.py positive4_plus.npz
    python -B verify_graded.py

The first command proves (1) on its own. The second is a separate check.
The third verifies the only additional inequalities needed for (2).
In detail, expand $q(t,C)-(1-t)^3(p-ts^2)$ by writing
$I-t|\Omega\rangle\langle\Omega|=(1-2t)I+
t(2I-|\Omega\rangle\langle\Omega|)$ with unnormalized $\Omega$.
The coefficients of $t^j(1-2t)^{4-j}$ for $j=1,2,3$ are the
nonnegative $E_j$ of the intermediate bounds, the constant-index
coefficient is zero and the last one is $16q(1/2,C)-\delta$.

## 3. Proof of the zero classification

Suppose $q(1/2,C)=0$. Then (1) forces equal nonzero eigenvalues
and every summand of $D$ to vanish. Let $f,g$ be the multilinear
forms of orthonormal eigenvectors, with an independent covector
variable at each physical site. Remove their greatest common factor.
By multihomogeneity it uses whole sites and represents a common
spectator vector $w$. At each remaining site $i$ the reduced
forms have a ratio depending on the covector there. Otherwise their
linear coefficient vectors are generically proportional and the
same linear factor at that site divides both over the fraction field
of the other variables, hence after clearing content also in the
polynomial ring by Gauss's lemma. This contradicts coprimality.

For each such $i$, contract all other sites of the original pair
by covectors $z$. The two resulting vectors $u(z),v(z)$ at $i$
are generically independent by the ratio criterion. If $z'$ differs
only at $j$, vanishing of the $i,j$ summand gives
$$
      u(z)\wedge v(z)\wedge h(z')=0,\qquad h=u,v .
$$
Indeed use the same covector on three slots outside $i,j$,
two identical ones and a third arbitrary one at $j$, and the
two distinct qubit labels followed by either label. On those
covectors $I-A_j$ acts as identity. Alternation at $i$ gives the
displayed relation. Thus the two-plane is fixed when changing one
covector at a time between generic tuples. All intermediate tuples
can be taken generic simultaneously by finitely many open minor
conditions. Polynomial continuation and the spanning property of
product covectors put the local support at $i$ in that fixed plane.
At least one such site exists by independence. This is the qualitative
part of the three-replica plane criterion.

It follows that $C$ factors over $m$ active qubits and the
spectator projector. The latter contributes a strictly positive
factor to $q$, since for a rank-one projector $|w\rangle\langle w|$
the value is the expectation of $\bigotimes (I-F/2)$ on $w\otimes w$
and each factor is at least $I/2$. On the active sites the local
quadratic form, in matrix vectorization, compresses to
$I-|\Omega_2\rangle\langle\Omega_2|/2$. Applying $J$ to the
second factor turns this into the projector on the symmetric square.
Thus for orthonormal active eigenvectors $u,v$ the value vanishes
exactly when
$$
                   u(z)(\Theta u)(z)+v(z)(\Theta v)(z)=0 .
$$
Here vector names also denote their multilinear forms. Evaluation
on equal covectors at each pair detects the symmetric projection
because squares span the symmetric square. Now $u,v$ are coprime
by construction, so multidegrees give
$\Theta u=c v,\ \Theta v=-c u$ with $|c|=1$. Applying $\Theta$
twice forces $(-1)^m=-1$. Conversely for odd $m$ the antiunitary
squares to $-I$, so $u,\Theta u$ are orthogonal and the displayed
polynomial vanishes. This proves (3) in both directions.
