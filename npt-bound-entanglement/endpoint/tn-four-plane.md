# The sharp trace-norm bound on a common plane for four qutrits

28 December 2026. Integer certificates and a determinant argument.

## 1. Result and scope

Fix a complex two-plane $V\subset(\mathbb C^3)^{\otimes4}$. Let
$0\ne C=\Pi_V C\Pi_V$ be any complex operator supported there,
including nonnormal operators. Write $a\ge b\ge0$ for its singular
values on $V$, $s=a+b$, $p=a^2+b^2$ and $d=ab$.
We use $t=-\alpha$ and
$$
 q(t,C)=\sum_{J\subseteq[4]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2.
$$
For a unit vector $z$ on the four sites and an extra qubit label
define $D(z)$ as in [positive-four.md](positive-four.md). This is
the mean over twelve ordered pairs $i\ne j$ of the squared norm
of the projection of $z^{\otimes3}$ onto the alternating subspace
at $i$, its orthogonal complement at $j$ and the symmetric
subspaces at the other two sites, leaving the labels alone.
Let $D_V=D(z_0)$ for any purification $z_0$ of $\Pi_V/2$.
A label unitary preserves all projections so $D_V$ is well defined.

**Theorem.** For $0\le t\le1/2$,
$$
 \boxed{\quad q(t,C)\ \ge\ (1-t)^3(p-ts^2)+8t^4\,d\,\frac{b}{s}\,D_V .\quad}       \tag{1}
$$
In particular $16q(1/2,C)\ge (a-b)^2+8dbD_V/s$. The first
term of (1) gives the exact minimum at each fixed singular spectrum
when the plane may vary. A positive matrix at one site with this
spectrum tensored with pure projectors at the other three attains
it. No claim of optimality is made for the coefficient of $D_V$.
For $0<t<1/2$ the only minimizers are the stated products up to a
phase and site order, by [the intermediate equalities](graded-four.md).

**Endpoint zeros.** Every nonzero common-plane zero is of the following
form up to a nonzero complex scalar and site order
$$
        (P_u-(-1)^m P_{\Theta u})\otimes P_w,\qquad
        P_v=|v\rangle\langle v|.                                \tag{2}
$$
There are $1\le m\le4$ active qubit subspaces, one at each chosen
site. The normalized vectors $u,w$ are on the active and spectator
spaces respectively, with $w=1$ allowed on the empty product.
The spin flip $\Theta=J^{\otimes m}\circ\mathrm{conjugation}$
uses $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
in orthonormal qubit bases. We require $\langle u,\Theta u\rangle=0$,
automatic for odd $m$. Equation (2) describes zeros of the endpoint
form. It does not purport to classify equality with the positive
number $(a-b)^2$ for all unequal singular values.

[Mishra and Senthilkumar prove endpoint nonnegativity on common planes](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes/FOUR_COPY_THEOREMS.md).
Their [trace-norm question in §9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1229)
motivates the sharper bound here. The four-copy result requires a
common plane. The unrestricted endpoint, allowing unrelated range
and co-range, remains open in this work.

## 2. The signed identity

For any nonzero Hermitian $C$ of rank at most two and any
purification $z$ of $|C|/s$, we prove
$$
                   16 q(1/2,C)\ \ge\ (a-b)^2+s^2 D(z).           \tag{3}
$$
The positive and negative semidefinite cases follow from
[the positive certificate](positive-four.md). In the remaining
case write $C=xx^*-yy^*$ for orthogonal vectors $x,y$
and scale to $\|x\|^2+\|y\|^2=1$. Here $(a-b)^2=(\operatorname{Tr}C)^2$
and $z=x\otimes e_0+y\otimes e_1$.

Call the two vectors the letters a and b within a word. For
$f=2,3,4$ let $X_f$ be the mean of the rank-one outer product
of the vector for the word $\mathrm a^f\mathrm b^{4-f}$.
Apply independent Haar unitaries at the four physical sites,
simultaneously across replicas. Also average over physical site
permutations, letter exchange and complex conjugation. These
operations preserve both sides of (3). In particular label exchange
negates $C$ and leaves its quadratic value unchanged. We do not
normalize the individual $X_f$.

Write $F_{i,jk}$ for the swap at site i between slots j and k,
numbering the slots 0 to 3. Define
$$
  K_{jk}=\bigotimes_{i=1}^4(2F_{i,jk}-I)-I,\qquad
  k_{f,jk}=\operatorname{Tr}(K_{jk}X_f).
$$
Expansion of the swap product between vectors $u,v$ evaluates the
polarization $16 q(1/2;P_u,P_v)$. Indeed swapping the complement
of J pairs their reductions after tracing J. The identity being
subtracted gives $\|u\|^2\|v\|^2$. Hence
$$
 L=k_{4,01}+2 k_{3,01}-2 k_{3,03}+k_{2,01}-2 k_{2,02}
   =\tfrac12\big[16q(1/2,C)-(\operatorname{Tr} C)^2\big].          \tag{4}
$$
One can see the factors by padding with two slots weighted by
$(\|x\|^2+\|y\|^2)^2=1$. Sum over all sixteen words with sign
positive if the first two letters agree and negative otherwise.
Identify each word with its complement after averaging, then divide
by two. For two occurrences of each letter, the two same-letter
terms and four mixed terms contribute $k_{2,01}-2 k_{2,02}$.

Write $B=6^4 D(z)/2$. On slots 0, 1, 2 take the signed and
unsigned sums of their six permutations, denoted by $V_-,V_+$.
The physical product
$$
               V_-\otimes(6I-V_-)\otimes V_+\otimes V_+
$$
has expectation $6^4 D(z)$ after site averaging, with slot 3
padded and labels untouched. The label identity records identical
words on both sides. Summing the test over one of each complementary
pair therefore gives B. Sort each word's slots simultaneously in
ket and bra to evaluate it on $X_f$.

The exact checked identity is
$$
  6^4 L-B =
  \sum_\ell \operatorname{Tr}\big(Y_\ell W_\ell^T J_\ell^T
                     G_\ell(X) J_\ell W_\ell\big)
             +\sum_j c_j\, \operatorname{Tr}(P_j^* X_{f_j}).       \tag{5}
$$
Here $P_j$ denotes a tensor product of slot permutations at the four
sites. The code's residual adds the orthogonality terms to the positive
tests and subtracts the left side. All $c_j$ are rational, with
no sign constraint. For each such term one slot occupied by one
letter is carried into a slot occupied by the other at **every**
site. The inner product therefore has a factor $\langle x,y\rangle$
or its conjugate and vanishes, including after averaging.

Each $G_\ell$ is the mean projector of a direct sum of word
vectors, now conjugating the letters printed as capitals. The word
lists are

    (aabb)  (aaab)  (aaaa)
    (abbB, aabA)  (aabB, aaaA)  (aaaB)
    (bbBB, abAB, aaAA)  (abBB, aaAB)  (aaBB)

For the block from words $u,v$, exchange the ket and bra indices
at each capital slot. The two sides now have the same letter
multiplicities. Exchange letters throughout if necessary to make
$f\ge2$, then sort ket and bra separately to read an entry of
$X_f$. This is exactly the local index rule in integer_bell.py.
The direct-sum construction proves positivity, including every
off-diagonal block in its full matrix. The $J_\ell$ are tensor
products of four real integer matrices repeated on each summand.
The $W_\ell$ are arbitrary real integer columns and $Y_\ell$
are positive definite rational matrices. Thus (5) proves (3).

### Exact verification of (5)

Schur–Weyl duality places each $X_f$ in the span of tensor products
of local permutation matrices. It is invariant under independent
left and right equal-letter slot permutations, ordinary transpose
and site permutations. For $f=2$ it is also invariant under
simultaneous conjugation exchanging the two letter blocks. Therefore
the orbit sums of those products span the required space. Linear
dependencies are allowed.

In signed4.npz the labels select the word group and the four local
columns J for each compression W. The corrected rational entries
are the concatenated lower triangles of the matrices Y, followed
by the coefficients of the orthogonality equations. To check
positive definiteness for a block of order r, the verifier takes
the entrywise floor of $2^{64}Y$, subtracts $rI$ and checks
that the resulting symmetric matrix M has strictly positive
coefficients in $\det(xI+M)$. Real eigenvalues and absence of a
nonnegative root give positive definiteness of M. The rounding
perturbation has norm below r. The largest order is 32.

With common denominators cleared, the verifier forms $WYW^T$.
For each word pair it contracts the appropriate submatrix with
the four local entries of the reordered and partially transposed
permutation matrices in the J columns. For scalar terms use the
permutation Gram matrices. The common site symmetry permits storing
the four factors on commuting monomials of degree four. The shared
integer routine in verify_single.py changes basis by polynomial
substitution, multiplying all terms by the same factor $4!$
to allow directional differentiation. It accounts for repeated
indices at input and output and adds all terms within each orbit.
There are 411 positive blocks, 10,837 independent triangle entries,
47 orthogonality equations and 935 orbit sums, split as 500, 373
and 62. All residuals are zero with a 2,052-bit common denominator.
The independent modular audit builds all $3\cdot24^4=995,328$
ordered entries and constructs the target by summing all sixteen
binary words. It uses three primes and imports no primary verifier.

## 3. Transfer with a geometric remainder

For Hermitian H on V put $d_H=|\det H|$, $s_H=\|H\|_1$,
$p_H=\|H\|_F^2$ and define
$$
 \phi(x)=(1-\sqrt{1-4x})/2,\qquad
 G(H)=8d_H\phi(d_H/s_H^2).
$$
Set $G(0)=0$ and use the same definitions for arbitrary complex
matrices on V. Thus $G(C)=8db/s$.
If H has absolute eigenvalues $a'\ge b'$, write
$\lambda=a'/s_H,\ \mu=b'/s_H$.
In the purification of $|H|/s_H$ the three-label components with
all labels equal contribute zero to D. Indeed simultaneous slot
symmetry and the symmetric tests at the two remaining sites would
force alternation at j as soon as there is alternation at i.
All other components come with weight $\lambda^2\mu$ or
$\lambda\mu^2$, compared with $1/8$ for the balanced purification
of the plane. Consequently $s_H^2D(z)\ge8s_H^2\lambda\mu^2D_V
=G(H)D_V$, also when $d_H=0$. Applying (3) gives
$$
                  Q(H)\ge p_H-2d_H+G(H)D_V,\qquad Q=16q(1/2,\cdot).
$$

Use the determinant rotation from the three-site argument.
Decompose $C=H+iK$ on V into Hermitian parts. Rotating C by a
phase rotates this real pair. Choose a rotation diagonalizing the
real quadratic form $\det(xH+yK)$, with $d_H\ge d_K$.
Then $p=p_H+p_K$, $Q(C)=Q(H)+Q(K)$, and
$\det(rH+iK)=r^2\det H-\det K$. The first two identities use
the reality of inner products between Hermitian partial traces.
We may disregard a zero matrix among the two by (3).

If the determinants have opposite signs or one vanishes, then
$d=d_H+d_K$ and $s^2=s_H^2+s_K^2$. The function $x\phi(x)$
is convex on $[0,1/4]$ since $\phi$ is nonnegative, increasing
and convex there. Jensen's inequality with weights $s_H^2/s^2$
and $s_K^2/s^2$ gives $G(H)+G(K)\ge G(C)$. Add the two bounds.

If the signs agree and are nonzero, take $r=\sqrt{d_K/d_H}$.
Now $B=rH+iK$ has rank at most one, so $Q(B)\ge p_B$
by the minimum eigenvalue of each swap factor $2I-F$ in the
rank-one formula. Since $d=(1-r^2)d_H$ and
$$
      \frac{d_H}{s_H^2}=\frac{d_H}{p_H+2d_H}\ge\frac{d}{p+2d},
$$
we obtain
$$
 Q(C)=(1-r^2)Q(H)+Q(B)
 \ge p-2d+(1-r^2)G(H)D_V\ge p-2d+G(C)D_V .
$$
This proves the endpoint part of (1). The exact intermediate
inequalities of [graded-four.md](graded-four.md) give
$$
 q(t,C)-(1-t)^3(p-ts^2)\ge t^4\,[16 q(1/2,C)-(a-b)^2],
$$
which proves (1) on the whole interval.

## 4. Classification of the common-plane zeros

Suppose $q(1/2,C)=0$. Both Hermitian parts have nonnegative
value, so choose a nonzero part H. It has value zero and by (3)
must have two equal nonzero singular values. Therefore its range
is V and $D_V=0$. Section 3 of [positive-four.md](positive-four.md)
proves the following consequence of $D_V=0$. Remove the common
multilinear factor of an orthonormal frame. It gives a spectator
vector w and leaves a coprime frame $u,v$ supported on fixed
two-dimensional local spaces at every remaining site. Applying a
unitary frame change preserves the common factor. Choose the frame
to diagonalize H. After scaling H acts as $P_u+\epsilon P_v$
on the active part, $\epsilon=\pm1$.

The spectator projector contributes a strictly positive factor.
On the active qubits the zero condition after applying J at the
second member of each pair is
$$
          u(z)(\Theta u)(z)+\epsilon v(z)(\Theta v)(z)=0 .
$$
This follows from the local symmetric-square projection as in the
positive proof. Coprimality and multidegrees give
$\Theta u=c v,\ \Theta v=-\epsilon c u$ for a unit scalar c.
The square of the antiunitary gives $(-1)^m=-\epsilon$.
Conversely these relations hold in (2) and force value zero.

For completeness the kernel on this whole plane is one-dimensional
over the complex numbers. Write the active part of a common-plane
operator as $u r^*+v t^*$ with $r,t$ in the plane. The same
projection condition reads $u(\Theta r)+v(\Theta t)=0$ as a
polynomial. It forces $\Theta r=c'v,\ \Theta t=-c'u$ for one
complex scalar $c'$, hence the operator is a complex multiple of
H. This proves (2), including the nonnormal input case.

## 5. Reproduction

Run with Python, NumPy and python-flint, keeping assertions enabled,
in the directory containing the archive contents.

    python -B verify_signed4.py
    python -B audit_signed4.py
    python -B verify_positive4.py positive4_plus.npz
    python -B audit_positive4.py positive4_plus.npz
    python -B verify_graded.py
    python -B check_signed4.py

The first, third and fifth commands supply the exact algebra for the
theorem. The two audits are independent modular checks. The last
script uses indexed partial traces and direct tensor projections,
with seed 501. It checked 100 complex cases, 20 Hermitian cases and
24 explicit zeros, with largest zero error below $3.8\cdot10^{-14}$.
No numerical result is needed as a hypothesis.

SHA-256 of signed4.npz is
a630425689d75f170c615a6ffcedf7b77788e4a2c6df37e58e54c4461e2fb427.
