# Every two-qutrit plane has a separable Werner compression

**Scope.** Let $H=\mathbb C^3\otimes\mathbb C^3$ and $U:\mathbb C^2\to H$
be any isometry. Set $\rho_i=\operatorname{Tr}_{\ne i}(UU^*/2)$
for $i=1,2$ and $\Delta(U)=\det\rho_1+\det\rho_2$.
Write $R=I-F/2$, with $F$ the swap of two qutrits. Group tensor
factors by party. Then
$$
  (U^*\otimes I_H)R^{\otimes2}(U\otimes I_H)
        -\frac4{11}\Delta(U)\,I_{2}\otimes I_H
       \quad\text{is separable across } 2\mid9.                    \tag{1}
$$
Here $R$ is unnormalized. The result addresses the two-copy case of
the one-sided separability question in
[Mishra and Senthilkumar, §§6 and 11](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/compression-notes/NOTES.md#L1048-L1064).
The pinned source is Ansh Mishra and Aryan Senthilkumar,
*Compressions, black-box averages and large-n checks for the Werner endpoint*
(October 2026), §11, lines 1048–1063 of `compression-notes/NOTES.md`,
commit `7d358036d24acc3bf7efa35075dff964cce25067`,
Git blob `268a9f1ed6bce62ca32c8753910b9f7248f85c41`.
The authors pose the one-sided question for all copy counts and
describe numerical evidence for two and three copies.
Our two-copy theorem gives a pair-removal rule for the Werner endpoint. Unrestricted
four-copy nonnegativity remains open in this work.

## Reduction to a dual test

Use a qubit $Q$ last, and put $\Psi(X)=\operatorname{Tr}(X)I_3-X/2$.
For a unit $a\in H\otimes Q$ with qubit marginal $I_2/2$, set
$P=aa^*$, $\Omega=(\Psi\otimes\Psi\otimes\mathrm{id}_Q)(P)$.
Use the marginals of $a$ to define $\Delta=\det P_1+\det P_2$.
We will prove
$$
             \Omega-\frac2{11}\Delta I_{18}\in\mathrm{Sep}(H:Q).
                                                                    \tag{2}
$$
For (1), take $a=2^{-1/2}\sum_j\overline{Ue_j}\otimes e_j$.
The physical marginals are conjugates of $\rho_i$, with the same
determinants. Transposing the full $H$ in $2\Omega$ and reordering
the factors gives the compression in (1). Indeed the Choi matrix of
$T\circ\Psi$ is $I-F/2$. Partial transposition preserves the
separable cone. A further local filter on $Q$ gives the unshifted
separability assertion for every input $a$, including deficient rank.

By finite-dimensional cone duality (or separation of a point from the
closed convex cone of separable operators), it suffices to pair (2)
with every Hermitian $B$ on $H\otimes Q$ satisfying
$\langle h\otimes u,B(h\otimes u)\rangle\ge0$ for all $h,u$.
The cone is closed since its unit-trace section is the convex hull of a
compact set. We only assume this product test on $B$.

## Four slots and exact linear identity

Number the slots $0,1,2,3$, form $P^{\otimes3}\otimes B$, and
group by local system. Average by conjugation with the fourth tensor
power of $U_1\otimes U_2\otimes V$ for independent Haar unitaries of
sizes $3,3,2$, then by interchange of the two physical systems and
by simultaneous entrywise conjugation. Denote this average by $Y$.
All averages preserve the real objective
$q=\operatorname{Tr}(B\Omega)$ and $\Delta\operatorname{Tr}B$.
In particular $q$ is the pairing with the product of the operators
$I-F_{03}/2,I-F_{03}/2,F_{03}$ on the three local systems, identity
on slots 1 and 2. This follows by expanding the swaps.

For $\pi\in S_4$, let $V_\pi$ send a basis word $x$ to
$(x_{\pi^{-1}(0)},\ldots,x_{\pi^{-1}(3)})$. By the permutation
commutant theorem (Schur–Weyl duality), $Y$ is a linear combination
of $V_\pi\otimes V_\tau\otimes V_\gamma$ in dimensions $3,3,2$.
Since $Y$ is real symmetric we may take real coefficients constant
under simultaneous inversion. They can also be constant under exchange
of $\pi,\tau$, and simultaneous left and independent simultaneous
right multiplication by permutations fixing slot 3. To see the latter,
the three input ket factors are identical and the same holds on the
bra side. Average any expansion over these operations. Uniqueness and
linear independence are unnecessary. There are 163 orbits. Write $x$
for the coefficient per word, one coordinate for each orbit.

A test row is therefore obtained by evaluating it on each permutation
word and summing within orbits. The verifier uses the following tests.

* **Target.** In the physical systems use the row
  $2G_3(1,-)-G_3((03),-)$ twice, with
  $G_d(p,g)=\operatorname{Tr}(V_p^*V_g)$. In the qubit system use
  $G_2((03),-)$. This gives $4q$. Multiply by 33 and subtract
  eight times the test with the unnormalized three-slot alternator in
  the first physical system and identity elsewhere. Before site
  averaging this alternator has expectation
  $6\det P_1\,\operatorname{Tr}B$, by the determinant formula on
  three copies of the marginal. Its average is
  $3\Delta\operatorname{Tr}B$. Thus the row $c$ satisfies
  $cx=132q-24\Delta\operatorname{Tr}B$.
* **Equalities.** Use permutations fixing slot 0 on both physical
  systems. On the qubit use $2V_p-V_{p'}$, where $p$ moves slot
  0 and $p'$ removes 0 from its cycle, leaving 0 fixed. These
  rows $E$ vanish on $x$. Indeed tracing out the physical factors
  of slot 0 leaves $I_2/2$ on its qubit, so a permutation passing
  through that slot contributes half the bypassed contraction.
* **Positive matrices.** Transpose all systems of the first $j$
  slots, $0\le j\le3$, then compress the slot-3 qubit to
  $|0\rangle$. For every integrand in $Y$ this gives, up to
  reordering, a product of copies of $P$ or $\bar P$ in the
  transformed bases and a positive compression
  $\langle u|B|u\rangle_Q$ or its conjugate. Thus the result is
  positive semidefinite. In particular every further compression is
  positive. The data use integer column maps
  $(R_\ell\otimes S_\ell\otimes T_\ell)W_\ell$ on the remaining
  spaces of dimensions $81,81,8$. Denote the resulting matrices by
  $M_\ell(x)$. No positivity of $B$ on entangled vectors was used.

The supplied integer identity is
$$
      d\,cx=\sum_{\ell=1}^{44}\operatorname{Tr}
                       (Z_\ell M_\ell(x))+e^T E x,
              \qquad d>0,\qquad Z_\ell\succ0.                    \tag{3}
$$
The verifier constructs a row for each lower triangular entry of
$M_\ell$, doubling off-diagonals since the orbit sum is symmetric.
It checks all coefficients of (3) on the 163 coordinates without
rounding. Integer characteristic polynomials of the real symmetric
$Z_\ell$ have strictly alternating coefficients, which excludes
zero and negative eigenvalues by evaluating at nonpositive arguments.
Consequently $cx\ge0$. Division by 132 proves (2).
Equivalently, writing $S$ for the unshifted compression in (1),
the two normalizations of the same target are
$$
  33\cdot4\,\Omega-8\cdot3\,\Delta I
       \ \xrightarrow{\ \mathrm{PT}_H,\ \mathrm{reorder}\ }\
  33\cdot2\,S-8\cdot3\,\Delta I.
$$
Thus the coefficients are $24/132=2/11$ on the unit-vector
output and $24/66=4/11$ on the isometric compression.

## Pair removal and equality

For $C$ on $n$ qutrits put
$q_n(C)=\sum_J(-1/2)^{|J|}\|\operatorname{Tr}_J C\|_F^2$, including
the empty set. Equivalently the vectorized matrix is tested against
$(I-|\Omega_3\rangle\langle\Omega_3|/2)^{\otimes n}$, with
$\Omega_3=\sum_i|ii\rangle$. Write $\mathrm{EP}_m$ for
nonnegativity at rank at most two on $m$ sites.

Suppose $\operatorname{rank} C\le2$ and the range is contained in
$U\mathbb C^2\otimes H_{\rm rest}$ on a chosen pair. Let $C_{ij}$
be the blocks in the two rows of that plane and nine columns of the
opposite pair. Under $\mathrm{EP}_{n-2}$,
$$
            q_n(C)\ \ge\ \frac4{11}\Delta(U)
                   \sum_{i=1}^2\sum_{j=1}^9 q_{n-2}(C_{ij})\ \ge0.
                                                                    \tag{4}
$$
Indeed transpose the second party in (1), decompose the separable
remainder into positive product dyads, and use $\mathrm{EP}_{n-2}$
for each contracted matrix. Left and right contractions preserve the
rank bound. Taking $C^*$ gives the co-range version. Disjoint pairs
can be removed successively, choosing either side separately for each
pair. Contractions preserve the stated support at the other pairs.
Thus arbitrary many such pairs and up to three free qutrits are
allowed, using the established three-copy endpoint. For four copies
only the two-copy endpoint is needed, which also follows from (1) by
compressing to the range of a rank-two test.

The strict part of (4) concerns the slice sum. There can be zeros
with $\Delta>0$ if the pair belongs entirely to a spectator.
For four copies all nonzero zeros in this class are spin wedges as
defined in [zeros-three.md](zeros-three.md). If either local
marginal is singular, the range is thin at one site and
[thin-zeros.md](thin-zeros.md) applies. Otherwise (4) forces
all row and column contractions to have zero value. Indeed it holds
in every orthonormal basis of the row plane and of the column pair.
Write $C=AB^*$ with two columns, and use arbitrary row and column
contractions $A(u),B(v)$. There is a nonempty open product of
parameters for which $A(u)B(v)^*\ne0$, hence it has rank two by
strict positivity at rank one. By the two-copy zero classification,
on a smaller open product we may take the same nonempty active set
$J$ with full local rank two there, removing common local line
factors to the spectator. This follows as in thin-zeros.md by fixing
the maximal local ranks and using the finite closed cover of normalized
spin-wedge families.

The active local planes of $A(u)$ and $B(v)$ agree and are fixed
since $u,v$ vary independently. In these planes both maps factor as
a spectator vector times a two-column active map. Fix $v$. For
active maps $P(u),Q(v)$ the relation
$Q(v)^*E^{\otimes |J|}\propto E P(u)^T$, with
$E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$,
forces $P(u)$ to be fixed projectively. Likewise $Q(v)$ is fixed
projectively. Membership in either resulting linear subspace extends
from the open sets by linearity. Thus $C$ is that active spin wedge
times a spectator dyad which includes the entire removed pair. This
same argument works with any number of remaining sites if their
endpoint and zero classification hold and $\Delta>0$.

## Reproduction

Run from the folder containing the data, with NumPy and python-flint
available, without optimization flags.

~~~text
python -B integer_sep.py
python -B audit_sep.py
python -B check_sep.py
~~~

The main check uses 44 symmetric matrices of sizes at most 9, 301
lower triangular entries, 32 nonzero equality coefficients and a
232-bit positive denominator. All 163 residuals are zero. The second
script uses a different permutation construction, fraction-free
leading minors and direct summation over the symmetry group at
three moduli on 13,824 words. It supplements the exact check. The optional third script checks
64 complex Choi normalizations and four-copy slice bounds in binary64,
including a spectator example with positive determinant sum and zero
value. Its error threshold is 1e-11.
SHA-256 of separable2.npz is
29bb985232ad963c3e900357c55175771f620a369397e771157560c602e91065.

Run python -B check_sep_scale.py for an additional numerical comparison of the two normalizations on 40 planes.
