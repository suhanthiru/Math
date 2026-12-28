# A matrix trace-norm bound for the crossed Werner terms

28 December 2026. This is a strengthening on a class of reference
vectors and a limitation on the proof. The strengthening sums
trace norms **before** the terms are added. It does not establish
the unrestricted endpoint.

## Statement

Use finite-dimensional local factors of dimensions at least two.
Write $\Phi_i=|\Omega_i\rangle\langle\Omega_i|$ with
$\Omega_i=\sum_j |jj\rangle$, and let $F_i$ swap the two parties
at i. Use the endpoint operator $M=\bigotimes_i(I-\Phi_i/2)$,
grouping all row factors and all column factors. Mark k sites in a set J,
and let $M_0$ be the endpoint on the unmarked sites. For each $s\subseteq J$ put
$$
   T_s=\bigotimes_{i\in J}(I-[i\in s]\Phi_i)\otimes M_0,\qquad
   N=\sum_s T_s=2^k M,\qquad P=N^\Gamma .
$$
Partial transpose $\Gamma$ is on the **row** factors.
For row vectors p and x in ket notation let $V_p=p\otimes I$
and $D_p=V_p^* N V_p$, and likewise for x. These D's are strictly
positive for nonzero vectors by the positivity of P on products.

**Theorem.** Suppose $p=(\bigotimes_{i\in J}p_i)\otimes p_0$
is product on the marked sites. If there are unmarked sites
assume $p_0$ has the certificate (2) below for $M_0$. For arbitrary
x and any two rectangular matrices Y,Z with as many rows as the
column space has dimensions,
$$
 \boxed{\quad
 \sum_{s\subseteq J}\|Y^* V_p^*T_s V_x Z\|_*
 \ \le\
 \big[\operatorname{Tr}(Y^*D_pY)\operatorname{Tr}(Z^*D_xZ)\big]^{1/2}.
 \quad}                                                        \tag{1}
$$
Here $\|\cdot\|_*$ is the sum of singular values. With all sites
marked there is no other assumption on p. The theorem also allows
arbitrarily many unmarked qutrits in products of arbitrary pairs
and singletons and the blocks of [dicke-reference.md](dicke-reference.md).

For single columns $Y=\bar v,\ Z=\bar y$ this is the sum of
absolute values of the individual polarized terms for $pv^*$
and $xy^*$. Taking the absolute value only after summation gives
the crossed Cauchy–Schwarz inequality and hence nonnegativity on the
span of these two dyads. The ordinary crossed test is discussed in
[Mishra and Senthilkumar, Corollary 6](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L244-L263).
If the single-column statement of (1) held with all sites marked and
unrestricted p, that alone would settle the endpoint. We do not know
whether this strengthening holds.

## A sufficient matrix condition

The usual certificate for one reference on the unmarked sites is
$$
 -P_0\preceq K_0\preceq P_0,\qquad
 K_0^\Gamma\succeq R_0=M_0 V_{p_0}(V_{p_0}^*M_0 V_{p_0})^{-1} V_{p_0}^* M_0,
 \qquad P_0=M_0^\Gamma.                                        \tag{2}
$$
One may transpose $K_0$ if a proof uses the opposite partial
transpose. See [the pair construction](../draft.md).

Set $W_s=T_s V_p,\ R_{st}=W_s D_p^{-1}W_t^*$.
For block matrices partial transpose here acts **only on the row party
inside each block**. Consider the following sufficient interpolation,
where $K=[K_{st}]$ and $G_s$ are Hermitian as whole operators,
and $G=\operatorname{diag}_s G_s$.
$$
   \sum_s G_s=P,\qquad G\pm K\succeq0,\qquad
                  [K_{st}^\Gamma]\succeq [R_{st}].                \tag{3}
$$
These conditions imply $G_s\succeq0$. They tensorize across disjoint
sets of sites since $W_s,D_p$ factor and the last two sides of
the lower bound are PSD. For the two signs use, for example,
$$
 G\otimes G'-K\otimes K'=
 \tfrac12[(G-K)\otimes(G'+K')+(G+K)\otimes(G'-K')].
$$
With a one-element index set (2) supplies (3).

To prove (1) from (3), take arbitrary contractions
$U_s:\mathbb C^b\to\mathbb C^a$, with a and b the respective
column counts of Y and Z. Put $L=\sum_s W_s^*\otimes U_s$.
Congruence by the stack of $I\otimes U_s$ gives
$$
   L^*(D_p^{-1}\otimes I_a)L
     \preceq \sum_{s,t} K_{st}^\Gamma\otimes U_s^*U_t.
$$
The partial transpose of the right side is bounded by
$\sum_s G_s\otimes U_s^*U_s\preceq P\otimes I_b$.
Test on the product of x with the vector of column entries of Z,
denoted $|Z\rangle=\sum_j Z_j\otimes e_j$. Partial transpose
conjugates x for this test. Thus the quadratic value of the left
side is at most $\operatorname{Tr}(Z^*D_x Z)$. Cauchy–Schwarz
against $(D_p^{1/2}\otimes I_a)|Y\rangle$ gives the stated right
side as a bound on
$\left|\sum_{s,i,j}(Y^*V_p^*T_sV_xZ)_{ij}(U_s)_{ij}\right|$.
The independent contractions give exactly the sum of trace norms
by duality.

## One marked site in every dimension

Take $p=e_0$ after a simultaneous change of local basis. The basis
change on the column is conjugate to the row change, and scaling p
is immaterial. Then
$$
 P=2I-F,\quad D_p=\operatorname{diag}(1,2,\ldots,2),\quad
 W_0 e_i=|0i\rangle,\quad
 W_1 e_0=-\sum_{j\ne0}|jj\rangle,\quad W_1e_i=|0i\rangle\ (i\ne0).
$$
Use $K_{st}=R_{st}^\Gamma$. On the line 00 take $(G_0,G_1)=(1,0)$.
Only $K_{00}=1$ is nonzero. On $e_0^\perp\otimes e_0^\perp$
take $(G_0,G_1)=(0,P)$. Only $K_{11}=F$ is nonzero. These
restrictions satisfy both signs.

On each pair $e=|0i\rangle,f=|i0\rangle$, $i\ne0$, take
$$
 G_0=\begin{pmatrix}1&-1\\-1&2\end{pmatrix},\qquad
 G_1=ee^*,\qquad
 K_{00}=K_{11}=\tfrac12 ee^*,\quad K_{01}=(e/2-f)e^*.
$$
The remaining block is $K_{10}=K_{01}^*$.
Here $G-K$ is the outer product of the stacked vector
$(\sqrt2(e/2-f),-e/\sqrt2)$. Reversing the sign on its second
component and adding $\operatorname{diag}(ee^*,ee^*)$ gives
$G+K$. These spaces reduce all the matrices and exhaust the basis.
This proves (3) and the theorem. The independent integer check
verify_variation.py tests the displayed construction for dimensions
two through seven.

## An obstruction on two marked sites

Condition (3) cannot extend to all entangled references. Even at two
qubit sites with $p=00+11$ it is infeasible. This also rules it out
for the same vector embedded in two qutrits. This conclusion concerns
the sufficient matrix interpolation only.

Indeed take positive matrices A,B on the four subset indices and both
parties. Suppose every diagonal block of $A+B$ is the same Y, and
$Z=(B-A)^\Gamma\succeq0$. Feasibility in (3) would imply
$$
 0\le\operatorname{Tr}(A(G+K)+B(G-K))
 \le \operatorname{Tr}(YP)-\operatorname{Tr}(Z[R_{st}]).
$$
The two integer arrays in cb-dual.json give positive definite A,B,Z
of size 64. The two traces are 199104 and $1285885/6$, respectively,
so the difference is $-91261/6$. The checker constructs the W's from
the local matrix elements of $I$ and $I-\Phi$, builds D by
summation and inverts it exactly. It checks the three definite matrices
by characteristic polynomial coefficients and the diagonal identities
by direct comparison.

For the embedding, compress every physical party to the two chosen
levels. P and all $T_s$ compress to the qubit formulas. On the
column basis words D preserves the pattern of third symbols, since
a third symbol in the column input of $T_s V_p$ is unmatched by the
binary reference and remains an unmatched column symbol in the output.
An identity or a maximally entangled projector cannot create an
unmatched third symbol. Thus the compressed $R_{st}$ also agree.
The real product compressions commute with partial transpose, which
would give the impossible qubit certificate.

## Reproduction

    python -B verify_variation.py
    python -B verify_cb_dual.py

Use Python and python-flint with assertions enabled. The scripts need
only cb-dual.json. The transcripts are verify_variation.log and
verify_cb_dual.log.
