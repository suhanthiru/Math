# A sharp bound on one identity factor for four qutrits

28 December 2026. Computer-assisted theorem with an integer certificate.

## 1. Statement

Let $C$ be any complex matrix of rank at most two on
$H=(\mathbb C^3)^{\otimes4}$. Write
$$
 p=\|C\|_F^2,\quad S_i=\sum_{|J|=i}\|\operatorname{Tr}_J C\|_F^2,\quad
 q=q_4(C)=\sum_{i=0}^4(-1/2)^i S_i.
$$
Use the orthogonal decomposition of each local matrix space into scalars
and traceless matrices. Write $P_j$ for the squared Frobenius norm of
the part with exactly $j$ scalar factors. In particular
$$
 \sum_j z^jP_j=\sum_i ((z-1)/3)^i S_i,\quad
 P_1=S_1/3-2S_2/9+S_3/9-4S_4/81 .
$$
Indeed the scalar projection at a site is trace followed by insertion
of $I_3/3$. Expand the product of the four maps that scale this
projection by $z$ and act identically on its complement.

For a two-plane $V\subset H$ put
$$
 D(V)=\sum_{i=1}^4\det\operatorname{Tr}_{\widehat i}(\Pi_V/2),\qquad
 D=\max\{D(V),D(W)\}.
$$
Here $\Pi_V$ is the orthogonal projection, and the trace retains site
$i$. Take any two-planes containing the range and co-range, respectively.
When $C$ has rank two these are unique.

**Theorem.** With no restrictions on the two planes,
$$
 \boxed{P_1+\tfrac14P_2+\tfrac38P_3+\tfrac5{16}P_4
       \ \le\ (2/3-D/48)p.}                                      \tag{1}
$$
In particular the best universal constant in $P_1\le c p$ is $2/3$.
With the Werner convention $\rho=(I+\alpha F)/(9+3\alpha)$ this implies
at $\alpha=-1/2$
$$
 q\ \ge\ \frac{pD}{32}-\frac38P_2-\frac9{16}P_3-\frac{15}{32}P_4
 \ \ge\ \frac{pD}{32}-\frac{S_2}{24}.                              \tag{2}
$$
Thus $S_2\le3pD/4$ suffices for nonnegativity. This includes every
$C$ with all two-site partial traces zero. A negative witness would
require $12P_2+18P_3+15P_4>pD$. We have not established
nonnegativity for all four-copy inputs.

The first implication follows by inserting
$q=p-3P_1/2-3P_2/4-9P_3/8-15P_4/16$. For the second use
$S_2=9(P_2+3P_3+6P_4)$.
For sharpness take $\operatorname{diag}(1,1,0)$ times three
off-diagonal matrix units on the other sites. Its values satisfy
$P_1=2p/3,\ q=D=S_2=0$.

The unrestricted sector bound also gives a sharp singular value inequality.
For each $i$ take $X_i$ on the other three qutrits with all its
single-site partial traces zero. Let $X=\sum_i I_i\otimes X_i$ with
the identity inserted at the indicated site. Then
$$
            \sigma_1(X)^2+\sigma_2(X)^2\le2\sum_i\|X_i\|_F^2 .     \tag{3}
$$
The left side is the squared maximum of the Frobenius pairing with
unit matrices of rank at most two by the singular value decomposition.
Only their one-scalar parts pair with $X$. Apply Cauchy–Schwarz,
$P_1\le 2p/3$, and $\|X\|_F^2=3\sum_i\|X_i\|_F^2$ by orthogonality.
Conversely taking $X$ to be the one-scalar part of $C$ in (3) gives
the bound on $P_1$. A single nonzero dyadic $X_i$ made of three
off-diagonal matrix units attains (3).

## 2. Identity behind the certificate

The method uses permutation moments as in
[T. S. Tomar's four-replica work](https://hexagonmath.org/2611.00464v1).
This certificate uses one word with three copies of an isometric frame
and one further vector. It can be checked independently of the
optimization, the choices of frames, and any lower-copy theorem.

Take $p=1/2$ by homogeneity, omitting the zero matrix. Let $A$
be an isometry onto $V$ scaled by $1/\sqrt2$ and $B=2C^*A$.
Then $C=AB^*$, both have unit Frobenius norm and $A^*A=I_2/2$.
Let $a,b\in H\otimes Q,\ Q=\mathbb C^2$, be their vectorizations,
with $Q$ indexing the two columns. Form
$$
                  X=|a\,a\,a\,b\rangle\langle a\,a\,a\,b|.
$$
Average $X$ by the four independent physical unitary groups and the
qubit unitary group, each acting simultaneously on its four replicas.
Also average over permutations of sites and complex conjugation.
Use the same letter $X$ for this average. The objective and the sum
of the four determinant terms are invariant under these operations.
Labels of the replicas start at zero.

Let $g=(g_1,\ldots,g_4,g_Q)$ be a tuple of permutations of four
replicas. The associated $V_g$ sends the contents of slot $s$
to slot $g_i(s)$ at factor $i$, and likewise on the qubit.
Set $L_g=\operatorname{Tr}(V_g^*X)$.
A swap of replicas 0 and 3 at $Q$ and $i$ physical sites
evaluates $S_i/\binom4i$. Indeed the expectation before averaging
is the overlap of the reductions of $a,b$ to the swapped factors,
equal to $\|\operatorname{Tr}_J AB^*\|_F^2$.
The **unnormalized** alternator on replicas 0,1,2 at a single physical
site evaluates $6\det\rho_i$ before site averaging, where
$\rho_i=\operatorname{Tr}_{\widehat i}(\Pi_V/2)$.
This follows by diagonalizing $\rho_i$ on three replicas.
Its averaged value is therefore
$\mathcal A=3D(V)/2$.

The exact identity checked below has left side
$$
 T=864p-432S_1+252S_2-126S_3+59S_4-9\mathcal A
   =432(q+p-3P_1/2)-27D(V)/2.                                     \tag{4}
$$
The right side is a sum of positive tests plus isometry equations.
Consequently $q+p-3P_1/2\ge D(V)/32$ when $p=1/2$.
Restoring the scale gives $q+p-3P_1/2\ge pD(V)/16$.
Apply the same reasoning to $C^*$ to use $D$ in place of $D(V)$.
Inserting the expression for $q$ gives (1).

For clarity the two types of terms in (4) are defined here.

* An isometry equation has the form $2L_{(g,i)}-L_{(g,j)}=0$.
  Each physical permutation in $g$ fixes slot zero. Qubit permutation
  $i$ moves zero and $j$ is obtained by skipping zero in its cycle,
  leaving zero fixed. Contracting out the physical factors of the first
  $a$ gives $I_2/2$ on its qubit, proving the equation, also after
  the average.
* For a word among $aaab,aaaB,aabA,aaAB$, reorder and partially
  transpose replica slots so the indicated letters occur in that
  order with capitals transposed. More precisely, for each local
  matrix use the four ket and then four bra indices in word order.
  Swap the ket and bra indices at each capital, and sort each list
  stably by lowercase letter to read the corresponding entry of the
  original matrix. Call this transformation $G$. Each $G(X)$
  is positive semidefinite since the unaveraged moment is a product
  of replica projectors. A test is
  $\operatorname{Tr}(Y W^T J^T G(X) J W)$, where $J$ is a tensor
  product of five real integer matrices, $W$ is real integral and
  $Y$ is rational positive definite. Its sign holds for any such
  matrices of the right sizes. No spanning property of $J$ is used.

## 3. Exact verification

By Schur–Weyl duality, invariance under each local unitary group puts
$X$ in the complex span of the permutation matrices $V_g$.
Independent permutations of the first three ket and bra replicas
leave $X$ unchanged. So do a permutation of the sites and ordinary
transpose, since the average is real Hermitian. Applying this finite
averaging to the span shows that the sums of $V_g$ over the resulting
orbits span all the required $X$. Linear dependencies cause no problem.
It suffices to check a linear identity on each of the 6,892 orbit sums.

In the archive, the integer columns tagged with J and W specify the
positive tests. Labels give the word and the five local choices of J.
Rational coefficients are stored as a base numerator array with a
common denominator and sparse corrections. Read the lower triangle
of each symmetric $Y$ row by row, followed by the unrestricted
isometry coefficients. The verifier uses the corrected rationals
throughout. For positivity it floors $2^{64}Y$ entrywise and
subtracts $rI$, where $r$ is the block size. All coefficients of
the resulting matrix's $\det(xI+M)$ are strictly positive. Its
eigenvalues are real, so it is positive definite. The error between
the scaled real matrix and its entrywise floor has norm less than
$r$, establishing the required sign.

For each positive test the code forms $WYW^T$ after multiplying by
a common positive denominator. Its local coordinates are contracted
with $J_i^T G(V_h)J_i$ at each factor. An ordinary scalar test uses
the local permutation overlap matrices instead. The four physical
positions are exchangeable, so a coefficient on an ordered tuple
may be stored on the corresponding commuting monomial of degree four.
The transfer to physical permutation coordinates is ordinary linear
substitution in that polynomial. The verifier evaluates the substitution
by four directional derivatives, accounting for repeated-variable
factorials at input and output. It multiplies all identities by $4!$.
It then applies the qubit map and adds entries in each orbit.
All operations on unbounded values use integer arithmetic.

The primary check uses the files in this directory with Python, NumPy
and python-flint, and requires assertions enabled.

    python -B verify_single.py
    python -B audit_single.py
    python -B check_single.py

The first program checks all 600 positive matrices, 19,069 independent
symmetric entries, 178 isometry equations and all 6,892 orbit residuals.
The second is an independent modular diagnostic on all $24^5=7,962,624$
ordered entries using digit comparisons in place of the polynomial
substitution. The third checks the example below and the numerical
normalizations on complex rank-two controls.

## 4. Equality in the sharp sector bound

A nonzero rank-at-most-two matrix has $P_1=2p/3$ exactly in the following
family. Choose a nonempty active set $J$, qubit planes at its sites,
and let $E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
On the active planes take
$$
          K=(u v^T-v u^T)(E^{\otimes |J|})^{-1}
$$
for independent complex qubit tensors $u,v$. Require that **every
two-site partial trace of $K$ vanishes**. On the remaining sites
take a nonzero dyad $xy^*$, with the local supports of $x,y$
orthogonal at each remaining site. Tensor these two factors and
embed the active block by the same local isometries on both sides.

To prove this, equality in the bound forces $P_j=0$ for $j\ge2$,
$D=0$ and $q=0$ by (1). Rank one gives strict positivity of $q$
by the swap formula
$q(xy^*)=\langle x\otimes y,(I-F/2)^{\otimes4}x\otimes y\rangle$,
where $F$ is local swap. Thus $C$ has rank two. Vanishing of all
four determinants puts its range in a product of qubit planes.

Here are details of the qubit argument used in
[Mishra–Senthilkumar, §8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md).
Choose the row planes to be the first two levels. At one site the
quadratic form is an orthogonal projection on two-by-three matrices
with kernel the line of $[I_2\ 0]$. The linear map
$M\mapsto z^T M(Ez,w)^T$, with the column formed by appending
$w$ to $Ez$, has exactly this kernel. Tensor the maps using
disjoint variables. Their kernel equals that of the tensor product
of the projections by injectivity on the tensor product of the local
orthogonal complements. The rank-two zero therefore gives
$f_1(z)g_1(z,w)+f_2(z)g_2(z,w)=0$ for two independent row
polynomials and their column covectors. Each polynomial is homogeneous
of degree one in each site. Factor $f_1=h u,\ f_2=h v$ by their gcd.
Coprimality forces $g_1=v l,\ g_2=-u l$. Lowest and highest degrees
in each site add in products, so each factor is multihomogeneous.
The factors $h,l$ use the complementary sites to those of $u,v$.
Undoing the substitutions gives the displayed spin wedge times a dyad.
The same polynomial identity proves the converse zero condition.

Multiplication on the right by $E$ sends qubit scalars to skew
matrices and traceless matrices to symmetric ones. Consequently $K$
has only terms with an odd number of qubit scalar factors. At least
one single-site trace of the nonzero $K$ is nonzero. Since all double
traces of the full operator vanish, the active double traces vanish
and so does each spectator single-site trace of $xy^*$. The latter
means orthogonality of its local supports by writing out its fibers.
Conversely these conditions give $S_2=0$ and $q=0$, hence equality
in the sector bound. This argument concerns equality in $P_1\le 2p/3$.
It does not classify all endpoint zeros.

## 5. A family with full local supports

Here a word denotes the corresponding computational basis vector.
For real $L\ge1$ and $e=0$ or $1$, take
$$
\begin{aligned}
 x_0&=L[0000]+[2211]+[2120]+e[0011],&
 x_1&=L[1000]+[0112]+[1101],\\
 y_0&=L[0222]+[1101]+[0112],&
 y_1&=L[1222]+[2011]+[2220].
\end{aligned}
$$
Use $C=x_0y_0^*+x_1y_1^*$, $t=L^2$.
The two different planes use all three levels on every site. Within
each vector, distinct words differ at two or more sites. Thus each
one-site marginal of the plane projector is diagonal and its support
is read from the letters present. Every nonzero vector in either
plane has Schmidt rank at least two across **every** bipartition.
Indeed for a nonzero coefficient in the linear combination take
the first two indicated words of that vector. They differ everywhere,
and for any cut at least one of the two crossed words is absent from
the whole plane. This gives a nonzero two-by-two minor.

Direct partial traces give
$$
 \begin{split}
 p&=(2t+4+e^2)(t+2),\qquad S_1=4t^2+8t+6+(t+3)e^2,\\
 S_2&=e^2,\quad S_3=S_4=0,\qquad
 D(W)=\frac{t^2+8t+4}{4(t+2)^3},\\
 q&=4t+5+(2t+3)e^2/4 .
 \end{split}
$$
For $t\ge1$, $3pD(W)/4>1$, so (2) is strict also for $e=1$.
The normalized $q/p$ tends to zero. At $e=0$ all two-site traces
vanish. At $e=1$ one of them survives. This gives examples of the
scope of (2) arbitrarily close in value to the endpoint boundary.
