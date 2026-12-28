# Werner nonnegativity on planes through products of small Dicke states

28 December 2026. This gives a family at $\alpha=-1/2$ in local
dimension three. The other vector in the plane and the whole opposite
plane are unrestricted. The proof includes integer matrix checks.
The unrestricted four-copy and all-copy problems remain open here.

## Statement

Write $H_n=(\mathbb C^3)^{\otimes n}$,
$B_n=(\operatorname{span}\{0,1\})^{\otimes n}$ in ket notation, and
let $p_{n,h}$ be the normalized sum of the binary words with exactly
h ones. In particular $p_{n,1}$ is the W state. Let
$$
 q_N(C)=\sum_{S\subseteq[N]}(-1/2)^{|S|}\|\operatorname{Tr}_S C\|_F^2,
 \qquad L_n=2\big[(3/2)^n+3^n(2+\sqrt{3^n})\big].
$$

**Theorem.** Partition the N sites arbitrarily. Each part may be a
singleton, a pair, or a block in the table. On a singleton or pair
choose any unit vector. On a listed block one may use $p_{n,h}$
or any unit vector $p\in B_n$ at phase-adjusted Euclidean distance
at most $\gamma/(2L_n)$ from it. Independent local unitaries are
allowed on all sites. Form the tensor product of the chosen vectors.
If either the range or the co-range of a complex matrix C of rank two
contains that product, then $q_N(C)\ge0$. Rank one always gives a
positive value. Column h can be replaced by $n-h$ by interchanging
the binary letters.

| n | h | $\gamma$ | additional correcting sectors | checked mixed matrices | largest size |
|---:|---:|---:|:---|---:|---:|
|3|1|1/100|none|66|24|
|4|1|1/5000|right 1|132|96|
|4|2|1/2000|right 1|132|96|
|5|1|1/10000|right 1, 2|230|320|
|5|2|1/100000|right 1, 2 and left 1|230|320|

When all parts are listed blocks, Section 5 also classifies the
zeros. In particular for a single four-site block all nonzero zeros
have both planes supported on the same local qubit spaces. By
[the spin-neighborhood theorem](spin-neighborhood.md) and compactness,
four-copy positivity then persists in a neighborhood of these planes
in the **full** Grassmannian. The numerical radii above are within the
binary spaces only.

The uncorrected Schur test of
[Wu and Zou, §7](https://arxiv.org/abs/2608.02647) has an explicit
failure on W states, proved by
[Mishra and Senthilkumar, Proposition 7](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L313-L337).
Their [relative tests](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/relative-anchors/README.md)
treat single-excitation planes. Here even a second vector outside every
single-excitation sector is allowed. The [mixed-sector obstruction](mixed-anchor.md)
explains why the binary correction used for pairs cannot by itself
work for the four-site W reference. We retain the correction there
and add other positive matrices.

## 1. The tensor product test

On $H_n\otimes H_n$, with the slots grouped by party, use
$$
 M=(I-\Phi/2)^{\otimes n},\qquad P=M^\Gamma=(I-F/2)^{\otimes n}.
$$
Here $\Phi=|\Omega\rangle\langle\Omega|$,
$\Omega=\sum_{i=0}^2|ii\rangle$, F swaps the sites, and partial
transpose acts on the column party. Vectorize $u v^*$ as
$u\otimes\bar v$. Then $q_n$ is the form of M.
For a unit reference p put
$$
 V=p\otimes I,\quad D=V^*MV,\quad R=MV D^{-1}V^*M .
$$
Testing P on products gives $D\succeq2^{-n}I$. We construct
$$
               K^\Gamma=R+S,\quad S\succeq0,\quad
               P-K\succeq0,\quad P+K\succ0 .                       \tag{1}
$$
The first three quantities $M,P,R$ tensorize. Use the tensor
product of the K's. Each $P^{-1/2}KP^{-1/2}$ is a Hermitian
contraction, and the inequalities $K^\Gamma\succeq R\succeq0$
are preserved. For arbitrary pairs and singletons use the
[earlier exact proof](../draft.md), which needs only the weak plus
inequality.

Take adjoints if necessary and write $C=pv^*+xy^*$ on the combined
system, $p\perp x$. For $z=x\otimes\bar y$ completion of squares gives
$$
 q_N(C)=\|D^{1/2}(\bar v+D^{-1}V^*Mz)\|^2
 +\langle x\otimes y,(P-K)(x\otimes y)\rangle+\langle z,S z\rangle .
                                                               \tag{2}
$$
This proves the implication from the certificates. Local unitaries
are legitimate by simultaneous conjugation of C at the sites.

## 2. The binary sector and the remaining sectors

Both p and the perturbed references here are binary. Write $J$
for the inclusion $B_n\otimes B_n\subset H_n\otimes H_n$ and
$M_0=J^*MJ$. The set of occurrences of 2 in the input column of
$MV$ is exactly the set of positions where the output column has
2 and the row does not. This follows sitewise from $I-\Phi/2$.
Thus D preserves the input set. With $V_0=p\otimes I_{B_n}$,
$$
 R_0=J^*RJ=M_0V_0(V_0^*M_0V_0)^{-1}V_0^*M_0.
$$
Each factor of $M_0$ is the orthogonal projection off the identity
matrix, hence $S_0=J(M_0-R_0)J^*\succeq0$. Include it in S.

The independent phase rotations of the letter 2 leave the reference
unchanged. Hence $P,R^\Gamma,S_0^\Gamma$ preserve the list of
**total** counts of the letter 2 at each site of the two words. For
total counts all zero we now have $K=P$. The orthogonal complement
of this sector is called mixed below.

For the extra corrections on a specified set T of r sites use one
of the following subspaces.

* A right r sector has a binary row, and a column binary except for a
  2 exactly on T.
* A left r sector interchanges the two parties.

Take every set T of the listed size. On the right sector the
correction is
$$
  [(I-pp^*)\otimes I]\, (A/d)\,[(I-pp^*)\otimes I]                 \tag{3}
$$
in binary coordinates, with the r fixed letters removed. On the left
sector it is simply $A/d$. Here A and d are the integer array and
positive denominator in the corresponding JSON. The last r sites
are the specified ones, and all choices are obtained by permuting
sites. Sum these matrices and $S_0$ to obtain S. Partial transpose
of each additional term stays in its own subspace. In particular the
binary sector is unchanged.

Let $Q=(I-pp^*)\otimes I_{H_n}$. At the listed references the integer
checks in Section 6 prove that every added term is PSD, and on the
mixed sector
$$
                   P-K\succeq\gamma Q,\qquad P+K\succeq\gamma I .
                                                               \tag{4}
$$
Moreover $(P-K)(p\otimes H_n)=0$. Indeed $M-R$ annihilates
$p\otimes H_n$ by construction and so does S, and this property
is preserved by column partial transpose. Thus on each block
$$
       \ker(P-K)=(B_n\otimes B_n)+(p\otimes H_n).                 \tag{5}
$$

## 3. A radius inside the binary space

Let p now denote a center and $p'$ a permitted perturbation. Align
phases and set $\eta=\|p-p'\|$. There is a unitary U on the binary
row space sending p to $p'$, with $\|U-I\|=\eta$, by the plane
rotation. Extend it by identity. Recompute $S_0$ at $p'$ and
conjugate all additional corrections by $U\otimes I$. They remain
in their respective subspaces, since U preserves the binary row space
and fixes every row outside it. They kill $p'\otimes H_n$.

Conjugate the new problem back on the row side and put
$M'=(U^*\otimes I)M(U\otimes I)$, with $P'$ defined likewise.
This commutes with column partial transpose. We have
$\|M'-M\|\le2\eta$, $\|P'-P\|\le2(3/2)^n\eta$. Use unprimed V
for both problems. Put $A=MV D^{-1}$ and define $A',D',R'$ by
replacing M by $M'$. For $d=3^n$,
$$
 V^*M^2V\preceq(3/2)^n D,\qquad \|A\|\le\sqrt d .
$$
Indeed $M^2=(I-\Phi/4)^{\otimes n}$, and on products we can compare
the partial transposes by $I-F/4\preceq(3/2)(I-F/2)$. Use the
lower bound on D. The same proof applies to the primed quantities.
With $E=M'-M$ the resolvent identity gives
$$
 R'-R=EV A'^*+A V^*E-A V^*E V A'^* .
$$
Each summand has rank at most d. Its Frobenius norm is at most
$\sqrt d$ times its operator norm. Partial transpose is a Frobenius
isometry, so
$$
   \|P'-P\|+\|(R'-R)^\Gamma\|\le L_n\eta .
$$
In the mixed sector the additional corrections cancel under this
comparison. The minus inequality can be tested on $Q$'s range,
because both operators still kill $p\otimes H_n$ in this frame.
Hence (4) holds with half the margin and (5) persists for $p'$.
The all-binary sector is exact by construction.

## 4. Consequence for an individual block

For the listed states and their permitted perturbations, the second
term in (2) is at least $\gamma/2$ times
$$
          \|x\|^2\|y\|^2-\|\Pi_{B_n}x\|^2\|\Pi_{B_n}y\|^2 .
$$
This follows from (4), since $x\perp p$, and the binary-sector
projection preserves that orthogonality. Thus in an equality case x
and y are binary. The minimizing $\bar v=-D^{-1}V^*M z$ is then
binary too, by the input pattern rule of Section 2. This forces
both planes into the same product of qubit spaces. In particular a
zero with a single listed four-site block is thin.

## 5. Equality for products of listed blocks

Assume every block is listed, without arbitrary singletons or pairs.
Write $p=\bigotimes_j p_j$ for the chosen reference. Up to taking
an adjoint and undoing local unitaries, every nonzero zero in the
theorem has the form
$$
      p_I t^*\otimes (p_J x_J^T-x_J p_J^T)E_J^{-1},\qquad
 E_J=\bigotimes_{i\text{ in blocks }J}
             \begin{pmatrix}0&1\\-1&0\end{pmatrix}.                \tag{6}
$$
Here J is a nonempty set of whole blocks, I consists of the other
blocks, $p_I,p_J$ denote the respective products, and $t\ne0$
is arbitrary on I. Use the indicated binary embeddings on J. Take
$x_J$ binary and independent of $p_J$. Conversely every such
matrix has rank two, satisfies the support hypothesis and is a zero.

In fact the local contractions $P_j^{-1/2}K_jP_j^{-1/2}$ have
spectra in $(-1,1]$. The one-eigenspace of their tensor product
is the tensor product of their one-eigenspaces. Undoing the
congruences proves that the kernel for the global minus sign is
the tensor product of (5). Thus (2) forces x into the binary spaces
at every block. Projecting at j onto the orthogonal complement of
$p_j$ in the row and onto the nonbinary space in the column gives
zero. This is a tensor product of the projected x and projected y.
Let I consist of all blocks where x has the fixed factor $p_j$.
Then $x=p_I\otimes x_J$ and y is binary on J. The set J is nonempty
by independence. The formula for the minimizing v in (2) shows v
is likewise binary on J, by tensoring the pattern rule. On I the
contraction with the fixed row leaves the identity on columns since
$D_I^{-1}V_I^*M_I V_I=I$.

Consequently the form is that of $D_I\otimes M_{0,J}$ on the
remaining column and binary variables, up to their order. The first
factor is strictly positive and the second is PSD. At equality every
slice on a column word of I is a binary zero on J.

For completeness, the binary factorization step uses the polynomial
argument of [Mishra and Senthilkumar, §8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md).
Multiplication on the right by $E_J$ takes each local traceless
matrix space to symmetric matrices. Thus a binary slice C' is in the
kernel precisely when $z^T C'E_J z=0$ for every binary product z.
Indeed squares of local covectors span the symmetric squares. Regard
$z^T p_J$ and $z^T x_J$ as polynomials in the separate local
pairs of variables. The first is a product of irreducibles, one for
each whole block. A multihomogeneous polynomial of degree one at
each site can factor only by a partition of its sites, by comparing
minimum and maximum degrees in each pair. Each center has Schmidt
rank at least two across every nontrivial cut, by resolving its
excitation count on either side. At least two squared coefficients
are at least $1/\binom nh$, by counting words. Rank at least two persists in
the stated radii by the singular value perturbation bound. Hence
each chosen block factor is irreducible. No such factor divides the
polynomial for $x_J$, by the choice of I. The two polynomials are
coprime. Applied to $C'=p_J a^*+x_J b^*$, the vanishing identity
therefore makes $a^* E_J z$ a multiple of $z^T x_J$ and
$b^* E_J z$ the opposite multiple of $z^T p_J$. The multiples
are constants by degree. Combining the slices proves (6), and the
same test proves the converse.

## 6. Integer verification and independent reconstruction

    python -B verify_mix.py
    python -B audit_mix.py

Run from the folder containing the data, with assertions on and
NumPy, SciPy and python-flint installed. Use one BLAS thread.
The JSON names encode n, h and r, with an L for left sectors.
No numerical optimization is part of the verification.

The first script uses $2^n MV$ at the **unnormalized** sum p, which
does not change R. For a local output $i,j$ and reference symbol a,
the nonzero local row entries, indexed by input column b, have weights
$2[i=a][j=b]-[i=j][a=b]$. For $i=j$ this fixes $b=a$;
otherwise $a=i,b=j$ are required. The remaining input words split by
the set carrying 2 and the total number of ones. The script constructs
each corresponding $2^n D$ and uses exact inversion, giving
$2^n R$ as row products. The partial transpose crosses the two
column indices. For (3) the two projections use the squared norm
$\binom nh$ of the unnormalized sum.

The verification checks symmetry of the added matrices under
permutations preserving the last r sites, using adjacent generators
inside each part. Their entries conserve the row minus column count
of ones. Thus after partial transpose the blocks in (4) are indexed
by the total number of ones and the list of totals of 2 at every
site. Sorting the latter uses only simultaneous site permutations,
since the reference is symmetric. All nonzero lists are covered.
The mixed dimensions reconstructed with permutation multiplicities
are 665, 6305 and 58025 for n of 3, 4 and 5, respectively.

Clear denominators. For a symmetric integer matrix X of size at most
100 the checker tests nonnegative coefficients of $\det(zI+X)$
and counts the powers of z at zero. For larger matrices it checks the
specified independent kernel rows H exactly by $HX=0$ and disjoint
supports. Add a positive multiple of $H^TH$. A floating-point
inverse Cholesky factor proposes an integer matrix U after scaling
and rounding. The script checks that the integer congruence by U is
symmetric and strictly diagonally dominant with positive diagonal.
This forces positive definiteness before congruence too. None of
these conclusions depends on a tolerance.

The transcript verify_mix.log records all 790 mixed checks as well
as the ranks of the additional positive corrections. The two sizes
of the kernels on the mixed spaces are $3^n-2^n$ and zero.
The separate script audit_mix.py uses dense tensor contractions,
a triangular solve and eigenvalues in binary64. It treats all
site arrangements through n of four and one ordering of each list
at five, with tolerances at most $10^{-10}$. See audit_mix.log.
Its computations are supplementary. The certificate is the
integer test and the analytic argument above.
