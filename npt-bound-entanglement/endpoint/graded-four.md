# Sharp intermediate partial-trace inequalities for four qutrits

28 December 2026. Computer-assisted proof for unrestricted complex rank at most two.

## The inequalities

Let $C$ act on $(\mathbb C^3)^{\otimes4}$. Put $p=\|C\|_F^2$, $l=\|C\|_1^2$ and $\Delta=2p-l=(\sigma_1-\sigma_2)^2$, padding the singular values by zeros for rank below two. Define
$$
 S_i=\sum_{|J|=i}\|\operatorname{Tr}_J C\|_F^2,\qquad
 B_j=\sum_{i=0}^j(-1)^i 2^{j-i}{4-i\choose j-i}S_i.
$$
Then
$$
 \boxed{\quad B_j\ \ge {3\choose j}p+{3\choose j-1}\Delta,\qquad 1\le j\le3.\quad}
$$
Each bound is sharp for every singular spectrum. Take a positive diagonal matrix of rank at most two on a single site tensored with three rank-one projectors. Its generating polynomial is
$$
 \sum B_j u^j=(p+u\Delta)(1+u)^3.
$$
The case $j=1$ is a special case of the [Mishra–Senthilkumar nuclear-norm inequality](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/first-order-bound/README.md). Their [graded test](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/first-order-bound/code/rung_lp.py) uses $2^{-j}B_j$ and omits the term containing $\Delta$. They report that their linear combination of earlier results fails to derive the four-copy middle levels. The proof here certifies both middle levels including the singular-value term. No restriction on either support plane is imposed.

In expanded form the two middle bounds are
$$
 24p-6S_1+S_2\ge3p+3\Delta,\qquad
 32p-12S_1+4S_2-S_3\ge p+3\Delta.
$$
In particular, the sum over four choices of three sites of the endpoint quadratic form on those sites, leaving the remaining site untouched, is at least $(p+3\Delta)/8$. Leaving a site untouched means summing the quadratic form over its row and column slices.

For $q(t,C)=\sum_i(-t)^i S_i$, $t=-\alpha$, write $E_j=B_j-{3\choose j}p-{3\choose j-1}\Delta$. Then
$$
 q(t,C)-(1-t)^3(p-tl)=\sum_{j=1}^4 t^j(1-2t)^{4-j}E_j
 \ \ge\ t^4(16q(1/2,C)-\Delta),\quad 0\le t\le1/2.
$$
The inequality follows by expanding $I-t\Phi=(1-2t)I+t(2I-\Phi)$ with $\Phi=|\sum_i ii\rangle\langle\sum_i ii|$. Equivalently divide the left side by $t^4$ for $t>0$. As a function of $x=1/t-2$ it is $E_4+x E_3+x^2 E_2+x^3 E_1$, with nonnegative derivative on $x\ge0$. Thus any proof of the sharp curve at one $t_0\le1/2$ extends to every smaller nonnegative parameter. The same monotonicity holds for the weaker curve $(1-t)^3(1-2t)p$ by omitting $\Delta$ throughout. The sign of $B_4=16q(1/2,C)$ is unresolved.

## Sharp curve on a parameter interval

A fourth rational identity, with the same compression columns, gives
$$
 4^3 E_1+4^2\cdot 7 E_2+4\cdot7^2 E_3+7^3 E_4\ge0.
$$
By the monotonicity above this proves for $0\le t\le7/18$
$$
 \boxed{\quad q(t,C)\ge(1-t)^3(p-tl)\ge(1-t)^3(1-2t)p.\quad}
$$
For $0<t\le7/18$ the first inequality is equality exactly for the products described below, since the fourth certificate has positive definite multipliers on the same 97 compressions. The second inequality then requires equal singular values. In particular this gives the exact minimum for unit Frobenius norm. The identically zero input is understood separately. At zero parameter every input is a minimizer at fixed Frobenius norm.

This determines a sharp value inside part of the NPT interval. The separate [four-copy nonnegativity bound](../draft.md) extends much farther in $t$ and gives no such minimum there. For comparison see [MacCormack and Bao's three-copy result](https://github.com/physical-superintelligence/oqp-batch-2026/tree/main/oqp02-three-copy-werner).

Run [verify_curve.py](verify_curve.py) as well as the commands below. It uses [curve4-7-18.json.gz](curve4-7-18.json.gz). The optional search can be rerun by importing the function run from [grade_curves.py](grade_curves.py) and calling it with arguments (4, [(7,18)], 23000, 1.e-5). Search outputs are written under the local work directory. Only the integer verifier is needed to certify the scalar inequality.

## Equality at any one intermediate level

For each $1\le j\le3$, equality for nonzero $C$ holds exactly for a phase times a positive operator on one site tensored with rank-one projectors on the other three, in any order.

Here is the deduction from the certificate below. With $\|C\|_1=1$, equality at just one level forces every compression $K_i^{\mathsf T}V_i(m)K_i$ to vanish, since the multiplier on that space is positive definite. The integer check of the stacked compression equations after restriction to $R$ gives rank 128. Appending the following three linear forms leaves that rank unchanged.

* $1-|\operatorname{Tr}C|^2$.
* The average of $\operatorname{Tr}[(I-F_i)(I-F_j)\rho^{\otimes2}]$ over distinct sites and the two choices $\rho=AA^*,BB^*$, with $F_i$ exchanging the two replicas at $i$.
* $E_4$.

The first equality implies $C$ is positive up to phase, by equality in the trace-norm inequality applied to its singular vectors. Thus $AA^*=BB^*=\rho$ is that positive operator. The second equality forces every individual term to vanish by positivity. For the reduced density on $i,j$ this puts the tensor square of its support in the kernel of $(I-F_i)(I-F_j)$. In particular each vector in the support has all two-by-two minors zero, so is a product. A subspace of products has a common factor on one side. Indeed two products with independent first factors and independent second factors would have a sum of rank two. Fix one product, then any others must share its first or its second factor, and both alternatives cannot be strict for different vectors. Hence at least one site of every pair has a pure marginal. At most one site is mixed. Pure marginals factor off, proving the assertion. The direct product calculation gives the converse.

## Why three replicas suffice for these bounds

By homogeneity assume $\|C\|_1=1$, as the zero case is immediate. Use an SVD to write $C=AB^*$ with $A^*A=B^*B=\operatorname{diag}(\sigma_1,\sigma_2)$. Let $a,b$ be their vectorizations on the physical sites and a two-dimensional column label $Q$. Both have unit norm and the same label density. Simultaneously rotate both vectors by independent Haar unitaries on the four sites and $Q$. Also average over physical site permutations, interchange of $a,b$, and complex conjugation. All these operations preserve the scalar targets. Conjugating the column basis corresponds to an allowed common right unitary.

Let $X_f$ denote the mean outer product of $a^{\otimes f}\otimes b^{\otimes(3-f)}$. On three replicas use $P_\pi|x_0,x_1,x_2\rangle=|x_{\pi^{-1}(0)},x_{\pi^{-1}(1)},x_{\pi^{-1}(2)}\rangle$. With $P_w$ the tensor product of these operators over the five local spaces, take moments $m_{f,w}=\operatorname{Tr}P_w^* X_f$. The averaging makes the moments real and invariant under inversion, physical permutations and independent left and right simultaneous slot permutations preserving the two letters. Reversing slots and interchanging letters reduces $f=0,1$ to $3,2$. There are 177 coordinates before linear relations.

The following relations suffice.

* Alternation on the label vanishes since $\bigwedge^3\mathbb C^2=0$. For each physical word the signed sum over the six label permutations is zero.
* If all physical permutations fix the last slot, tracing its physical spaces leaves just the common label density. One may replace the last $b$ by $a$, then move it to the front, cyclically relabelling the permutations on every space. This works for $f=0,1,2$. The only nonidentity physical permutation before this move is the swap of the first two slots.

The relation matrix has rank 47. Write $R$ for an integer basis matrix of its rational kernel, checked to have rank 130. No assumption that these exhaust the physical constraints is necessary.

The moment with all identities equals one. In the word $aab$, transposing slots 0 and 2 on $Q$ and on a subset $J$ of sites gives $\|\operatorname{Tr}_J C\|_F^2$ averaged over placements, by summing the column indices. Thus the value at $J=\varnothing$ is $p$, and summing over $i$ selected sites with coefficient ${4\choose j}{j\choose i}2^{j-i}(-1)^i$ gives $B_j$.

## Positive matrices used by the certificate

For $d=3,2$, let $G_d(\pi,\tau)=\operatorname{Tr}P_\pi^*P_\tau$. On each space Schur–Weyl duality says the three-replica unitary commutant is spanned by the permutations. Orthogonal projection onto that span reconstructs the twirl in the permutation basis from the moments by applying $\bigotimes_d G_d^+$, one factor per space. Here $+$ is the Moore–Penrose inverse. The program checks the defining inverse identities for the real symmetric matrices $120G_3^+$ and $144G_2^+$ with integer arithmetic.

For a word $u$ of three letters let $v_u$ be its tensor product vector. We use the mean outer products of the following vectors.

1. $v_{aaa}$ and $v_{aab}$ separately.
2. $v_{aab}$ with the factor in the last slot conjugated.
3. The direct sum $v_{aaa}\oplus v_{abb}$ with the last slot of each word conjugated.

These are all positive semidefinite. To read an entry block with the final slot conjugated, swap its last ket and bra indices. The two resulting words have the same letter counts. Independently sort their slots, using interchange of letters if necessary. The desired block now follows by reordering the indices of $X_f$ and undoing the swap. This also explains why the cross block in the third choice is available from the same moments. No positivity of a general partial transpose is assumed.

Take congruences by tensor products of the explicit integer columns in the function frames of [rungs.py](rungs.py), identically in both direct-sum components. Any columns suffice for validity. The resulting matrix-valued functions $V_i(m)$ are scaled by positive integers to clear inverse denominators and divided by positive common divisors. The verifier reconstructs them with a checked bound on fixed-width summation. All subsequent certificate products use arbitrary-size integers.

## The integer identities

[graded4.json.gz](graded4.json.gz) gives 97 choices of $i,K_i$, and for each level a positive denominator $d_j$ and the lower triangles of real symmetric integer matrices $W_{ij}$. With $e_j m=E_j$, the check is
$$
 \left[d_j e_j-\sum_i \operatorname{Tr}\big(K_i W_{ij}K_i^{\mathsf T} V_i(\,\cdot\,)\big)\right]R=0.
$$
Every $W_{ij}$ is positive definite. The verifier checks all coefficients of $\det(xI+W_{ij})$ are strictly positive, excluding a nonnegative real root. Symmetry makes the spectrum real. This proves $E_j\ge0$ on every physical input. The largest $W_{ij}$ is 41 by 41. Each identity uses 2,668 independent triangle entries, with zero residual on all 130 columns.

Run with Python 3, NumPy and python-flint, with assertions enabled.

    python -B verify_graded.py
    python -B audit_graded.py

The first command proves the identities directly. The second checks the conventions separately by constructing complex sparse balanced factors, contracting all slot permutations on their entries, comparing every orbit and the direct partial traces, and checking all 120 integer matrix blocks on this example. This second test is a diagnostic. The proof does not use sampling.

The optional search scripts [rung_solve.py](rung_solve.py) and [rung_round.py](rung_round.py) use SciPy as well. Running the latter in a clean directory with [rungs.py](rungs.py) and the solver regenerates a certificate. It restricts the matrices to kernels forced by the one-active-site equality family, alternates affine and positive-cone projections, then corrects rational rounding on a pivot submatrix. The verifier does not use a solver, a cached matrix or floating-point rank decisions.
