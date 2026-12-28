# An absolute overlap bound and the sharp three-site trace-norm curve

28 December 2026. All spaces are finite dimensional and complex.
The three local dimensions may differ. Set
$$
 q_n(t,C)=\sum_{J\subseteq[n]}(-t)^{|J|}
                    \|\operatorname{Tr}_J C\|_F^2,\quad 0\le t\le1/2.
$$
The Werner parameter in the question is $\alpha=-t$.
Let $p=\|C\|_F^2,\ N=\|C\|_*^2$, where the star subscript denotes
the nuclear norm.

**Theorem 1.** If the ranges of $C$ and $C^*$ lie in a common
two-dimensional subspace of a tripartite space, then
$$
                  q_3(t,C)\ \ge\ (1-t)^2(p-tN).                 \tag{1}
$$
This includes every normal operator of rank at most two, and allows
nonnormal operators on the plane. At $t=1/2$ the bound is
$(\sigma_1-\sigma_2)^2/8$. For every pair of singular values, equality
in (1) holds along the entire interval on a positive operator with
those eigenvalues on one site times unit pure projectors on the other
two. This follows by multiplying the three one-site forms.

This proves [the trace-norm conjecture TN, (9.1) of Mishra and
Senthilkumar](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1229)
under this common-plane hypothesis at three sites. At the endpoint
[Wu and Zou, Theorem 1.3 and §6](https://arxiv.org/pdf/2608.02647#page=10)
give the sharp positive rank-two estimate and nonnegativity on the
normal and common-plane sectors. We prove a bound with an absolute
value on every subset separately, and deduce (1). Our result leaves
the general three-site trace-norm conjecture and unrestricted
four-site endpoint open.

## 1. Products of projectors and signed overlaps

Use unit vectors $u,v$, projectors $P_w=ww^*$,
reductions $\rho_S^w=\operatorname{Tr}_{S^c}P_w$ and
$$
 \chi_S=\operatorname{Tr}(\rho_S^u\rho_S^v),\quad
 h=\chi_{123},\quad x_i=\chi_i,\quad y_i=\chi_{\bar i},\qquad
 d_i(w)=1-\operatorname{Tr}[(\rho_i^w)^2],\quad L(w)=\sum_i d_i(w).
$$
A bar denotes the complement. On two replicas let $F_i$ swap the
two copies of site i. For $R\subseteq\{1,2,3\}$ put
$$
 c_R=\langle u\otimes v, \prod_{i\in R}(I-F_i)
                  \prod_{i\notin R}F_i\,u\otimes v\rangle
     =\sum_{J\subseteq R}(-1)^{|R|-|J|}\chi_{\bar J}.
$$
The second expression follows by expansion and the swap identity.
Then $c_\emptyset=h$, $c_{123}\ge0$ and $\sum c_R=1$.
The six possibly negative entries, with their signs reversed, are
$$
             a_i=-c_i=h-y_i,\qquad
             b_i=-c_{\bar i}=y_j+y_k-x_i-h,\quad \{i,j,k\}=[3].
$$

**Theorem 2.** Without any orthogonality requirement,
$$
  B:=\sum_R(-c_R)_+\le\sqrt{L(u)L(v)},\qquad
  \sum_R |c_R|\le 1+2\sqrt{L(u)L(v)}.                           \tag{2}
$$
The two versions are equivalent. When $u=v$ they are equalities.

### Two elementary estimates

For a bipartite pure pair with coefficient matrices $U,V$ across
a cut $A|B$, set $X=UV^*$. Then $\|X\|_F^2=\chi_B$.
By taking the exterior square and applying the trace-norm
Cauchy–Schwarz inequality to the product,
$$
 \|X\|_*^2-\|X\|_F^2=2\|\wedge^2 X\|_*
 \le 2\|\wedge^2 U\|_F\|\wedge^2 V\|_F
 =\sqrt{d_B(u)d_B(v)}.                                          \tag{3}
$$
Indeed the singular values of an exterior square are the pairwise
products of singular values. Also
$|\langle u,v\rangle|^2=|\operatorname{Tr}X|^2\le\|X\|_*^2$.
Since pure-state reductions have the same nonzero spectrum across a
cut, the right side of (3) can equally use A. For mixed states on
$A\otimes B$, their Hilbert–Schmidt overlap minus the overlap
on B is still at most the square root of the product of the two
linear entropies on either A or B. To see this, decompose each state
independently into unit pure states, apply the pure inequality to
each pair, average, and use concavity of $1-\operatorname{Tr}\rho^2$
and of the square root.

We also need the following two-site bound on **every** matrix X,
writing $\mathcal T(X)=(\operatorname{Tr}_1 X,\operatorname{Tr}_2 X)$,
$$
        \|\mathcal T(X)\|_F^2\le\|X\|_*^2+|\operatorname{Tr}X|^2.    \tag{4}
$$
For a rank-one dyad the difference of right and left is the expectation
of $(I-F_1)(I-F_2)$ on its two factors, hence nonnegative. For
general nonzero X normalize the nuclear norm to one and write
$X=UDV^*$ with U,V isometries and D a density matrix. Decompose D
into pure densities with $\operatorname{Tr}(V^*U D)$ fixed. Indeed
on a support of dimension $r\ge2$ there is a nonzero Hermitian
direction satisfying the trace and complex expectation constraints
since $r^2>3$. Move in both directions to the boundary and iterate
on smaller supports. Each resulting dyad has nuclear norm one and
the same trace. Convexity of the squared norm gives (4).
For related and sharper rank-dependent estimates see
[Fraser et al.](https://arxiv.org/abs/2607.24309) and
[Mishra and Senthilkumar, Proposition 28](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1379-L1410).

### Sharing the bounds across three sites

Fix $s>0$ and write $\ell_i=(s d_i(u)+s^{-1}d_i(v))/2$.
These numbers are nonnegative and satisfy the triangle inequalities.
For each individual pure state $d_j+d_k-d_i$ is the expectation
of $(I-F_j)(I-F_k)$ on two identical copies. We have
$$
 a_i,\ h-x_i,\ b_i\le\ell_i,\qquad
 y_k-x_i\le\min(\ell_i,\ell_j).                                  \tag{5}
$$
The first two follow from (3) in the two orientations. The last
follows from its mixed-state extension to the pair ij. For $b_i$
take $X=\operatorname{Tr}_i(uv^*)$ on jk in (4). Its squared
Frobenius norm is $x_i$, its two squared partial-trace norms sum to
$y_j+y_k$, and its squared trace modulus is h. Hence
$b_i\le\|X\|_*^2-\|X\|_F^2\le\ell_i$ by (3).

Every subsum of the six numbers $a_i,b_i$ is at most
$\ell_1+\ell_2+\ell_3$. With at most one number at each index this
is immediate. Write $D_i=a_i+b_i$. The following list covers all
other choices up to relabeling.

* $D_i\le2\ell_i\le\sum\ell$.
* $D_i+a_j=a_i+y_k-x_i\le\ell_i+\ell_j$.
* $D_i+b_j=b_i+y_k-x_j\le\ell_i+\ell_j$. One more single
  term at k fits the remaining $\ell_k$.
* $D_i+a_j+a_k=(h-x_i)+(h-y_i)\le2\ell_i$.
* $D_i+D_j=2y_k-x_i-x_j\le\ell_i+\ell_j$, again allowing
  one more single term at k.
* $\sum_i D_i=\sum_i(y_i-x_i)\le\sum_i\ell_i$ by charging
  $y_{i+1}-x_i$ to $\ell_i$ cyclically.

Take all positive entries and then the infimum over s. This proves
(2), including a zero entropy by passage to the limit.

The stronger local claim $(-c_i)_++(-c_{\bar i})_+\le
\sqrt{d_i(u)d_i(v)}$ fails. On three qubits in binary order take
$$
 u=(0,-1,1,1,1,-2,2,3)/\sqrt{21},\quad
 v=(0,-1,1,-1,1,2,-2,3)/\sqrt{21}.
$$
On the first site the left side is $12/441$ and the right side
$10/441$. Thus the allocation among sites in this argument matters.
The example embeds in qutrits.

## 2. The entire Werner interval

Let $g_\nu(u,v)$ be the polarized form at $P_u,P_v$ divided
by $(1-t)^3$, where $\nu=t/(1-t)$ runs from zero to one. The
swap operator for one normalized factor is
$(F_i-tI)/(1-t)=F_i-\nu(I-F_i)$. Therefore
$$
 g_\nu(u,v)=\sum_R(-\nu)^{|R|}c_R,\qquad
 g_\nu(w,w)=1+(\nu+\nu^2)L(w).                                    \tag{6}
$$
For the second formula $c_i=-d_i(w)$, $c_{\bar i}=d_j(w)+d_k(w)-d_i(w)$
and $c_{123}=0$, since three antisymmetrizations have negative
total swap sign. This also proves the equality assertion of Theorem 2.

For nonempty R the coefficients are in $[-\nu,\nu^2]$.
The positive mass there is $1-h+B$ and the negative mass in
absolute value is B. Thus (2) gives the bound
$$
 |g_\nu(u,v)-h|\le \nu(1-h)+(\nu+\nu^2)\sqrt{L(u)L(v)}.            \tag{7}
$$
In particular for $C=zP_u+wP_v$ with arbitrary complex coefficients,
$$
 \frac{q_3(t,C)}{(1-t)^3}\ge p-2\nu |zw|(1-h)
       +(\nu+\nu^2)(|z|\sqrt{L(u)}-|w|\sqrt{L(v)})^2.              \tag{8}
$$
Here $|zw|(1-h)=\sigma_1\sigma_2$ by the determinant on the
plane, with zero in the dependent case. Since
$N=p+2\sigma_1\sigma_2$, dropping the square in (8) gives (1).
In particular (1) holds on the Hermitian sector by spectral
decomposition.

## 3. Passing from Hermitian to general operators on a plane

The following transfer works at any copy count. For fixed t let
$Q(C)=q_n(t,C)/(1-t)^n$. On a two-dimensional plane suppose
$$
                   Q(H)\ge p(H)-2\nu |\det H|
$$
for every Hermitian H supported on the plane. For rank-one C we
always have $Q(C)\ge p(C)$, since each normalized swap factor
$(I-tF_i)/(1-t)$ in the rank-one expression has minimum eigenvalue
one. The rank-one expression follows by expanding on the two factors
of the dyad.

Write $C=H+iK$ with H,K Hermitian on the plane. Multiplication by
a phase rotates this real pair. Choose the phase to diagonalize the
real quadratic form $\det(xH+yK)$, and interchange the two axes
with a sign if needed to get $|\det H|\ge|\det K|$. For all real a,
$$
 \det(aH+iK)=a^2\det H-\det K,\qquad
 Q(aH+iK)=a^2 Q(H)+Q(K),
$$
and the same additivity holds for p. The determinant identity uses
polynomial continuation. The other uses the reality of the
Hilbert–Schmidt product between Hermitian partial traces.

If the determinants have opposite signs or one vanishes, add the
two Hermitian bounds, using
$|\det C|=|\det H|+|\det K|$. Otherwise take
$a=\sqrt{\det K/\det H}\in(0,1]$, so $aH+iK$ has rank at most
one. Then
$$
 Q(C)=(1-a^2)Q(H)+Q(aH+iK)
       \ge p(C)-2\nu(1-a^2)|\det H|
       = p(C)-2\nu|\det C|.
$$
This proves Theorem 1. In particular the same argument would
transfer a sharp Hermitian four-site bound on any fixed plane to
that plane's full complex matrix algebra. It does not couple two
different planes.

## 4. Verification

Use Python without optimization flags in this directory.

    python -B verify_tn_plane.py
    python -B check_tn_plane.py

The first script uses only integers and rational arithmetic. It
checks all 64 choices of the signed entries against the coefficient
identities in (5) and the triangle inequalities, and recomputes
the qubit counterexample with explicit swaps. The second is an
independent numerical check of conventions using partial traces,
including complex nonnormal matrices, pure states with nonzero
overlap and the sharp examples. These tests supplement the proof.


The integer log verify_tn_plane.log has zero coefficient residuals.
The independent check in check_tn_plane.log used seed 648 with
local dimensions $(2,2,2),(3,3,3),(2,3,5),(3,4,5)$. It tested
160 pure pairs, 480 complex matrices on planes, including 244 in
the same-sign determinant case, and 480 sharp examples. The largest
identity error was below $8.1\cdot10^{-15}$ for tolerance
$2\cdot10^{-11}$. No numerical step supplies a theorem hypothesis.
