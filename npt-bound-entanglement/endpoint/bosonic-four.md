# Four copies of the qutrit Werner endpoint with one symmetric side

28 December 2026. This is a computer-assisted result with an exact
rational certificate. Its rank-two matrices may be non-Hermitian,
and only one of the two support spaces needs to be symmetric.
It leaves the four-copy problem with two arbitrary support spaces
and the all-copy endpoint open.

## Theorem

On $H=(\mathbb C^3)^{\otimes4}$ let $\Pi$ project onto
$S=\operatorname{Sym}^4\mathbb C^3$, of dimension 15. Put
$$
        q(C)=\sum_{J\subseteq[4]}(-1/2)^{|J|}
                              \|\operatorname{Tr}_J C\|_F^2.
$$
For every complex $C$ of rank at most two,
$$
          \boxed{\quad \Pi C=C\ \text{or}\ C\Pi=C
                         \quad\Longrightarrow\quad q(C)\ge0.\quad} \tag{1}
$$
Independent changes of the local single-site bases are permitted,
acting on C by common conjugation. Thus (1) also applies to any
local-unitary image of S on either side.

All nonzero zeros in (1) lie on a common qubit plane at all four
sites. In the corresponding coordinates they are exactly
$$
       C=(p r^T-r p^T)(E^{\otimes4})^{-1},\quad
       E=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
       p,r\in\operatorname{Sym}^4\mathbb C^2\text{ independent},     \tag{2}
$$
extended by zero to the larger space. In particular both nonzero
singular values are equal. Below we give an explicit determinant
bound on the fully symmetric block.

The [bosonic-sector notes of Mishra and Senthilkumar, §§1–4](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/bosonic-sector-notes/NOTES.md)
develop the spectrum, occupation cases and searches in this sector.
Their [four-replica work](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes/FOUR_COPY_THEOREMS.md)
addresses general Hermitian rank-two matrices at four copies.
[Tomar's paper](https://hexagonmath.org/2611.00464v1) is a source for
the Werner moment method. Here we use the diagonal unitary group on
the symmetric powers, with the exact tensor coordinates described
in [boson-paths.md](boson-paths.md). No claim of priority is made.

## Reduction and tested operator

By [symmetric-split.md, Eq. (1)](symmetric-split.md), if $\Pi C=C$
then $q(C)\ge q(C\Pi)$, and equality at this rank requires $C=C\Pi$.
Taking adjoints handles the other side. We therefore work on S on
both sides.

Let $Q=\mathbb C^2$, $K=S\otimes Q$. For nonzero C choose an
isometry $U:Q\to S$ whose range contains that of C. Put
$A=U/\sqrt2$, $B=C^*U/\|C\|_F$. Write
$a=\sum_i Ae_i\otimes e_i$, $b=\sum_i Be_i\otimes e_i$.
Then a,b are unit vectors, the qubit marginal of a is $I_2/2$,
and $AB^*=C/(\sqrt2\|C\|_F)$.
Let R be the compression to $S\otimes S$ of the product of the
four $I-F_j/2$, where $F_j$ swaps the two jth qutrits.
Use $W=R\otimes F_Q$ on two copies of K, regrouping physical
and label factors. Expanding the swaps on each dyad gives
$$
  \langle a\otimes b,W(a\otimes b)\rangle
     =q(AB^*)=\frac{q(C)}{2\|C\|_F^2}.                             \tag{3}
$$
In fact the mixed term for $u v^*,x y^*$ is the pairing of
$u\otimes y$ against $x\otimes v$ through R.

## Certificate identity

Use four registers $0,1,2,3$ of type K. Let $\Sigma$ symmetrize
the first three whole registers and put $Y=a^{\otimes3}\otimes b$.
Let $L$ be the orthogonal projection onto the physical
$\mathrm U(3)$ irreducibles on $S^{\otimes4}$ whose Young
diagram has a nonempty third row. Tensor this with identity on the
labels. The exact verification establishes
$$
 \boxed{\quad
 \Sigma\left[
 W_{23}-T-\sum_{J\in\{\{0\},\{3\},\{2,3\}\}}Z_J^{\Gamma_J}
             -\frac1{20000} L \right]\Sigma\succeq0 .\quad}          \tag{4}
$$
The $Z_J$ are positive semidefinite. Transposition is on the
specified whole registers. The term T acts by identity on the
physical part of register 0 and has partial trace zero over its
label. This form makes $\langle Y,TY\rangle=0$ for the chosen a.
Every partially transposed term has nonnegative expectation on Y
by conjugating the specified factors of this product vector.
Equations (3) and (4) give
$$
                  q(C)\ge \frac{\|C\|_F^2}{10000}\|LY\|^2.        \tag{5}
$$
This proves (1).

The following identifies the exact inputs to (4) and the operations
needed to check it. Use the simultaneous action of $\mathrm U(3)$
on the physical systems and of $\mathrm U(2)$ on the labels.
In path coordinates the supplied file boson4.json.gz has a common
positive denominator, a rectangular array for T, and three lists
of factors for the $Z_J$, in the order of (4).
The stored factors $M,H$ on a multiplicity block give numerator
$M H M^T$. Omitted blocks are zero. The verifier checks each H
by leading principal minors. The signed paths before the inverse
partial transpose list the untouched slots first, then the
transposed slots, both in original order. These charts have
respectively 74, 65 and 63 supplied positive blocks.

The T array is extended by the physical identity and its label
identity part is removed as described in Section 5 of boson-paths.md.
The objective $W_{23}$ uses the five physical eigenvalues of
Section 4 there and the two label swap eigenvalues. After subtracting
the three inverse partial transposes and T, the verifier subtracts
the shifted identity on the 63 three-row blocks and projects on both
sides by the six-term register average. It checks all 90 residual
matrices by exact rank and principal-minor tests. Their ranks sum
to 355. This verification uses none of the numerical assumptions
made to find the certificate.

## Determinant and equality

Let $\rho_a$ be the one-qutrit marginal of $aa^*$, tracing out the
label and the other three qutrits. It is also the marginal of
$UU^*/2$. Let $\rho_b$ be defined in the same way. Let P alternate
one physical qutrit from each of the first three registers. This
projection on the ambient tensor product annihilates every physical
irreducible with at most two rows. Indeed its image carries a factor
$\wedge^3\mathbb C^3=\det$, so all constituents have at least one
box in the third row. This argument applies even though P need not
preserve individual register symmetry. Therefore $PY=PLY$.
Its squared norm is the expectation of the normalized alternating
projector on $\rho_a^{\otimes3}$, namely $\det\rho_a$.
Choosing two a registers and the b register gives in the same way
$\operatorname{Tr}(\operatorname{adj}(\rho_a)\rho_b)/3$, by
polarization of the determinant. Thus for the fully symmetric block
$$
  q(C)\ge \frac{\|C\|_F^2}{10000}
   \max\{\det\rho_a,\ \operatorname{Tr}(\operatorname{adj}(\rho_a)\rho_b)/3\}.
                                                                    \tag{6}
$$
The choice of U at rank one may be arbitrary subject to the stated
range condition. The bound also holds after exchanging the two
sides with factors chosen anew. For a one-sided input the same bound
applies to its fully symmetric compression, with that compression's
norm and factors.

At equality in (1) for a nonzero C the splitting first forces both
sides into S. Equation (6) then forces $\rho_a$ to have rank exactly
two. It cannot have rank one, because the symmetric fourth power of
a line is one-dimensional and U is an isometry from a plane. The
second term forces $\rho_b$ to be supported in the same qubit
plane. All sites have those same supports by symmetry, so we may
restrict to the symmetric fourth power of that plane.

On the plane, the one-site map $X\mapsto X-\operatorname{Tr}(X)I/2$
is the traceless projection. Right multiplication by E takes this
to the symmetric-pair projection, as the scalar line goes to the
alternating line. Thus $q(C)=0$ exactly when the tensor
$D=C E^{\otimes4}$ has zero contraction against pairs of identical
covectors at every site. Equivalently $z^T D z=0$ for all product
vectors z. Both sides of D are symmetric in the four sites. Every
binary form of degree four over $\mathbb C$ splits into linear
factors, so the symmetrizations of such z fill
$\operatorname{Sym}^4\mathbb C^2$. Hence $D^T=-D$. Conversely
this skew condition gives the zero contractions. A nonzero skew
matrix of rank at most two is a single alternating product, proving
(2). In an orthonormal basis of its plane that product is a scalar
multiple of E, which proves the singular-value assertion.

## Reproduction

Use Python with assertions enabled, NumPy, and python-flint.
The check was run with Python 3.12, NumPy 2.5.4 and python-flint 0.9.0.

    python -B verify_boson4.py
    python -B check_symmetric_split.py

The first command requires only exact_paths.py and boson4.json.gz
besides the verifier. The certificate SHA-256 is
$\mathtt{3337f66f3504d37dc32d2ff183410fdf45b1c9a0f2a7f52d02d73f7a8964c2ea}$.
The common denominator has 611 bits. The second command checks
the identities of the analytic one-sided reduction independently
at small sizes. No sampled tests are used to infer (4).

An additional numerical check in check_boson_target.py directly compresses the four swap factors in an occupation basis and compares all 225 eigenvalues with the target formula. This is separate from the exact certificate.

A [separate numerical audit](boson-audit.md) reconstructs the certificate in orthonormal coordinates and checks twelve complex inputs. The exact rational verifier above remains the proof check.
