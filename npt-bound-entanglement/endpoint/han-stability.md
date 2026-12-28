# Dimension-free stability of the first-order partial-trace inequality

28 December 2026. **Research draft awaiting independent review.** This analytic argument applies to any number of sites, even with different local dimensions. It concerns the rank-free first-order inequality of [Mishra and Senthilkumar](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/first-order-bound). We use their block induction with its loss retained. This is separate from the still stronger trace-refined question in [refined-slice-obstruction.md](refined-slice-obstruction.md).

## 1. The bound

For a complex matrix $C$ on a finite tensor product write $p=\|C\|_F^2,\ l=\|C\|_1^2,\ \kappa=l-p$, with nuclear 1-norm. Define
$$
 \mathcal H(C)=\sum_i\big(p-\|\operatorname{Tr}_i C\|_F^2\big)+\kappa .
$$
Let $\mathcal D$ be the set of arbitrary scalar multiples of products of Hermitian matrices, and let $\mathcal E$ be the set of scalar multiples of products of one positive semidefinite factor of rank at most two and rank-one orthogonal projectors at every other site. Include zero and take Frobenius distances. For all $n\ge1$ and all local dimensions,
$$
 \boxed{\operatorname{dist}(C,\mathcal D)^2\le144\,\mathcal H(C)
                                   \quad\text{at any rank},}           \tag{1}
$$
$$
 \boxed{\operatorname{dist}(C,\mathcal E)^2\le616\,\mathcal H(C)
                                   \quad\text{at rank at most two}.}   \tag{2}
$$
In particular equality $\mathcal H(C)=0$ at rank at most two occurs precisely on $\mathcal E$, by direct multiplication for the converse. Neither constant depends on the dimensions or on $n$.

## 2. Retaining the block loss

Use a common basis on the row and column spaces of a chosen site, with blocks $C_{ij}$. Put $T=\sum_i C_{ii}$. The local slack satisfies
$$
 \eta:=p-\|T\|_F^2+\kappa-\sum_{ij}\kappa(C_{ij})
      \ \ge\ L:=\left(\sum_i\|C_{ii}\|_F\right)^2-\|T\|_F^2.           \tag{3}
$$
To see this use balanced factors $C=AB^*$, $A^*A=B^*B$ the singular value diagonal, with row blocks $A_i,B_i$. Write $M_i=A_i^*A_i,\ N_i=B_i^*B_i,\ x_i=\|M_i\|_F,\ y_i=\|N_i\|_F,\ m_i=\operatorname{Tr} M_i,\ n_i=\operatorname{Tr} N_i$. We have
$$
 \kappa(C_{ij})=2\|\wedge^2 C_{ij}\|_1
   \le 2\|\wedge^2 A_i\|_F\|\wedge^2 B_j\|_F
   =\sqrt{(m_i^2-x_i^2)(n_j^2-y_j^2)}
   \le m_i n_j-x_i y_j .
$$
The singular values of a second exterior power are the products of pairs of distinct singular values, indexed with multiplicities. The last inequality is Cauchy–Schwarz on the two coordinates of lengths $m_i,n_j$. Also $p(C_{ii})=\operatorname{Tr} M_iN_i\le x_i y_i$. Sum, use $\sum m_i=\sum n_i=\sqrt l$, and apply Cauchy–Schwarz to the sums of $\sqrt{x_i y_i}$. This proves (3). In every basis, for $n\ge2$,
$$
                \mathcal H(C)=\sum_{ij}\mathcal H(C_{ij})+\eta .       \tag{4}
$$
At one site $\mathcal H(C)=l-|\operatorname{Tr} C|^2\ge0$. This proves nonnegativity at every rank.

## 3. Dimension-free local approximation

Choose the basis in (3) to maximize $L$, and henceforth let $\eta$ refer to that choice. Then $L\le\eta$ in **every** basis at this site.

Let $D=T/\|T\|_F$, or any unit matrix if $T=0$. Take $V_{ij}=\langle D,C_{ij}\rangle$ with conjugate-linear first slot, $H=(V+V^*)/2$, $U=C-H\otimes D$. These transform by conjugation on changing basis and $\operatorname{Tr}_{\rm site}U=0$. For every basis put $s_i=H_{ii}$, so $\sum s_i=\|T\|_F$ and $\|C_{ii}\|_F^2=s_i^2+\|U_{ii}\|_F^2$. The triangle inequality for the real two-vectors $(s_i,\|U_{ii}\|_F)$ yields
$$
                       \left(\sum_i\|U_{ii}\|_F\right)^2\le L\le\eta. \tag{5}
$$
The use of the sum of norms before squaring removes a dimension factor.

If $g$ is a vector of independent standard complex Gaussians of variance one at this site of dimension $d$, radial separation and the Haar basis average in (5) give $\mathbb E\|U_{gg}\|_F=d\,\mathbb E_{\|v\|=1}\|U_{vv}\|_F\le\sqrt\eta$. Here $U_{vv}=(v^*\otimes I)U(v\otimes I)$. In real orthonormal coordinates on the space of the remaining matrices each component of $U_{gg}$ has form $g^*Rg$ with $R$ Hermitian and traceless. Diagonalizing $R$ and using the independent mean-one exponentials $|g_j|^2$ gives
$$
 \mathbb E (g^*Rg)^2=\operatorname{Tr}R^2,\qquad
 \mathbb E (g^*Rg)^4=3(\operatorname{Tr}R^2)^2+6\operatorname{Tr}R^4
                                             \le9(\operatorname{Tr}R^2)^2 .
$$
The sum of $\operatorname{Tr}R^2$ over these coordinates is $\|U\|_F^2$. For instance expand $U$ in a real orthonormal basis of Hermitian matrices on the site, which is also a complex orthonormal basis of the full matrix space, and take the real coordinates of the coefficient matrices. Cauchy–Schwarz on pairs of coordinates now shows
$$
 \mathbb E\|U_{gg}\|_F^2=p(U),\quad
 \mathbb E\|U_{gg}\|_F^4\le9p(U)^2 .
$$
Interpolation $\mathbb E X^2\le(\mathbb E X)^{2/3}(\mathbb E X^4)^{1/3}$ for $X\ge0$ implies $p(U)\le9\eta$.

Consequently we may project the local matrix factor of $C$ onto a complex line through a unit Hermitian matrix with squared error at most $9\eta$, choosing any such line if $H=0$. We may instead use a positive semidefinite unit matrix with squared error at most $10\eta$. Indeed in the eigenbasis of $H$, $\sum_i(\|C_{ii}\|_F^2-(s_i)_+^2)\le L$ since $\sum_i(s_i)_+\ge\|T\|_F$ and all cross products of the positive parts are bounded by the corresponding products of norms. Thus $\|H_-\|_F^2\le\eta$. Its tensor with $D$ is real orthogonal to $U$ by the definition of $H$. Replace $H$ by $H_+$, then project onto the resulting line.

## 4. Combining sites without a factor of $n$

Use the real product test in [uniform-stability.md, §1](uniform-stability.md), denoting its rejection probability by $F(X)$. Recall that this test uses a real Hermitian basis in each matrix space and a further factor of dimension two for the real and imaginary parts of the coefficients. Consequently it includes arbitrary complex scalar multiples in its elementary tensors. Its proof is independent of all dimensions. In particular (3)–(5) of that note hold here.

We prove $p(C)F(C)\le72\mathcal H(C)$ by induction. At one site, rotate the trace to be nonnegative and replace the right singular vectors by the left singular vectors. The positive matrix obtained has squared distance at most $2\sqrt l(\sqrt l-|\operatorname{Tr}C|)\le2\mathcal H(C)$ after accounting for phase. The product test upper bound yields the base.

Using the first projection of §3, write $C=H_0\otimes X+W$ with unit Hermitian $H_0$, $\sum_{ij}\overline{(H_0)_{ij}}W_{ij}=0$, and $p(W)\le9\eta$. The product test estimate (4) of the cited note gives
$$
 \sum_{ij}p(C_{ij})F(C_{ij})\ge p(C)F(X)-4p(W).
$$
Indeed the linear terms cancel by the displayed orthogonality and $K(hX)=hK(X)$ for complex scalars. For $h=0$ the same lower estimate with $F(X)$ in place of $F(0)$ holds directly by $0\le F\le1$. The estimate (5) of that note gives $p(C)F(C)\le p(C)F(X)+4p(W)$. Thus
$$
            p(C)F(C)\le\sum_{ij}p(C_{ij})F(C_{ij})+72\eta ,
$$
and (4) completes the induction. Since $\operatorname{dist}(C,\mathcal D)^2\le2p(C)F(C)$, (1) follows.

At rank at most two truncate a closest Hermitian product up to phase to its two largest eigenvalues in modulus. They can be chosen to differ in only one factor $h$, also in the presence of ties. The truncation costs at most a factor four in squared error because $C$ already has rank at most two. Project onto these spectator rank-one projectors with arbitrary matrix at $h$, at a cost of at most $576\mathcal H(C)$. For the active coefficient use the second approximation of §3 at $h$. The coefficient obtained by contracting $C$ against the product projectors has rank at most two, and its squared distance from a phase multiple of a positive matrix is at most $10\eta\le10\mathcal H(C)$. Truncate the latter to rank two, giving at most $40\mathcal H(C)$. The two discarded parts are orthogonal. This proves (2), including the case of a zero initial product by taking arbitrary projector directions. At one site use the base directly.


## 5. Controls

Run **python -B check_han_stability.py** and **python -B check_uniform_stability.py** with assertions enabled and NumPy. The former checks the scalar fourth moments on four integer spectra and 96 complex matrices of ranks from one through full, with site dimensions up to 18. It checks the block identities, the diagonal estimate, the coordinate reduction, and the product-test comparison on the all-qutrit cases. The maximum numerical discrepancy or negative slack in check_han_stability.log was below $1.25\cdot10^{-14}$. Neither numerical controls nor the NPT existence literature are used in the proof.
