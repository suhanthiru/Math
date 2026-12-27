# A four-copy bound for qutrit Werner states and a class of witnesses at the endpoint

Research draft · 27 December 2026 · computer-assisted inequalities

**Results.** In the convention $\rho(3,\alpha)=(I+\alpha F)/(9+3\alpha)$, where $F$ swaps the two qutrits, four copies are undistillable for
$$
                    -0.4979122768\le \alpha\le 1 .
$$
This extends the stated $-0.4979$ bound of [Tomar, Theorem 1.4](https://hexagonmath.org/pdf/2611.00464v1) by $0.0000122768$. The gain closes about $0.585\%$ of that bound's gap to $-1/2$. It comes from combining two of [Tomar's existing certificates](https://doi.org/10.5281/zenodo.25668346).

At $\alpha=-1/2$, for **any number of qutrit copies**, we also exclude all rank-two witnesses whose range or co-range contains a nonzero vector factoring over disjoint pairs and single sites. Each pair may have arbitrary Schmidt coefficients. The other direction in that plane and the opposite support are unrestricted. This second result uses a separate polynomial certificate. Neither result settles unrestricted four-copy distillability at $-1/2$.

## 1. Test and benchmarks

Write $t=-\alpha$, $\Omega=\sum_{i=0}^2|ii\rangle$, $\Phi=|\Omega\rangle\langle\Omega|$, $M_k(t)=(I-t\Phi)^{\otimes k}$. Order the row factors together and the column factors together. Under vectorization $C\mapsto\sum C_{ij}|i\rangle|j\rangle$, Schmidt rank across the two parties equals matrix rank. By the [partial-trace criterion](https://arxiv.org/abs/2310.05726) a distillation witness is a complex matrix of rank at most two with
$$
 q_k(t,C)=\langle\mathrm{vec}\,C,M_k(t)\,\mathrm{vec}\,C\rangle
 =\sum_{J\subseteq[k]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2 <0 .
$$
The state is NPT for $\alpha<-1/3$. One copy has threshold $-1/2$ since $|\operatorname{Tr} C|^2\le 2\|C\|_F^2$. For every $k\ge1$, $C=\mathrm{diag}(1,1,0)\otimes |0\rangle\langle1|^{\otimes(k-1)}$ gives $2-4t$, strictly negative if $\alpha<-1/2$.

For three copies at $t=1/2$ we replayed Tomar's qutrit certificate. All 4,675 orbit residuals vanished exactly and all 715 multipliers were positive semidefinite (PSD). This reproduces the sharp threshold for $k=3$, hence also $k=2$ by padding with a traceless matrix unit. Nonnegativity for every rank-two test at $t>0$ descends to $0\le t'\le t$ by expanding each factor at $t'$ as a convex combination of its value at $t$ and $I$. Identity slots give sums over fixed row and column slices, which preserve rank at most two. For $t<0$ positivity is immediate.

## 2. A signed combination for four copies

Set $s=4979/10000$, $a=2489/5000$. For $\|C\|_F^2=1/2$ the four-replica identities of Tomar's §§3 and 8 give, for $r=s,a$,
$$
 q_4(r,C)=\nu_r+\sum_{b=1}^{4893}\mathrm{Tr}(Z_{b,r}H_b(C))+e_r(C),
 \qquad H_b(C)\succeq0,\quad |e_r(C)|\le\epsilon_r .
$$
The two files use identical compressions $H_b$. Our checker reconstructed the local indices, equalities, PSD tests and all 29,987 residual orbit sums at each parameter. The following numbers are rounded for readability. Exact fractions are in [four.json](four.json) and [neighbor.json](neighbor.json), with the [normalization and arithmetic](verification.md) given separately.

| $r$ | $\nu_r$ | $\epsilon_r$ |
|---|---:|---:|
| 0.4979 | $1.14808159\cdot10^{-5}$ | $1.859488\cdot10^{-12}$ |
| 0.4978 | $4.60827811\cdot10^{-5}$ | $2.792361\cdot10^{-13}$ |

In particular the first row alone reproduces the published four-copy result. The key additional calculation is that for $\gamma=100000/7866333$,
$$
 Z_{b,s}-\gamma Z_{b,a}\succeq0\qquad(1\le b\le4893).
$$
[combine.py](combine.py) checks the common bases and every characteristic polynomial after clearing denominators. This test justifies subtracting the identities. Subtracting scalar lower bounds would be invalid. Rescaling to unit Frobenius norm gives
$$
 q_4(s,C)-\gamma q_4(a,C)\ \ge\
 \mu=2[\nu_s-\epsilon_s-\gamma(\nu_a+\epsilon_a)] .
$$
Here $\mu\simeq 2.17899822815\cdot10^{-5}$. For $t=311195173/625000000$ and $\lambda=t/(s-\gamma a)$, compare the five eigenspaces with $j$ factors in the direction $\Omega$. With $f_j(r)=(1-3r)^j$ the differences
$$
 f_j(t)-1-\lambda\{f_j(s)-1-\gamma[f_j(a)-1]\}
$$
are zero for $j=0,1$ and strictly positive for $j=2,3,4$. Thus
$q_4(t,C)\ge1-\lambda(1-\gamma-\mu)>1.56\cdot10^{-11}$.
The same exact rational comparisons hold with a zero lower bound at $t_*=(s-\gamma a)/(1-\gamma-\mu)\simeq0.497912276807786$ [certificate](combined.json). Section 1 gives the interval. Tomar's estimated relaxation threshold near $0.49793$ is numerical. We do not claim to exceed that estimate.

## 3. The endpoint on planes through products of pairs

Let $M=M_k(1/2)$, let $\Gamma$ denote row partial transpose and put $P=M^\Gamma=(I-F/2)^{\otimes k}\succ0$. For a nonzero reference vector $p$ on the row side define
$$
 V=p\otimes I,\qquad D=V^*MV,\qquad R=MV D^{-1}V^*M .
$$
Here $D\succeq2^{-k}\|p\|^2I$ by testing $P$ on products. For a plane spanned by $p,u$, minimizing the test on $p\otimes z+u\otimes w$ over $z$ leaves the expectation of $M-R$ on $u\otimes w$. This is the switched Schur-complement argument of [Wu and Zou, §7](https://arxiv.org/abs/2608.02647), as developed for [two-copy reference vectors](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/single-excitation-range/README.md#proposition-10-two-copies-carrying-a-full-direction) by Mishra and Senthilkumar.

**Sufficient condition.** Find a Hermitian $K$ with
$$
                   -P\preceq K\preceq P,\qquad K^\Gamma\succeq R .
$$
Then $M-R=(P-K)^\Gamma+(K^\Gamma-R)$ is nonnegative on products. This condition is closed under tensor products of reference vectors. Indeed $P,M,R$ all factor, each $P^{-1/2}KP^{-1/2}$ is a Hermitian contraction, and $K^\Gamma\succeq R\succeq0$ preserves order on tensoring. The co-range case follows by taking $C^*$.

**Pair certificate.** Local unitary invariance and homogeneity reduce a pair to $p=|00\rangle+x|11\rangle+y|22\rangle$, $0\le y\le x\le1$. Restrict both row and column to levels 0 and 1 at each site, and on this two-level space form $M_0,R_0$ with reference $p_0=|00\rangle+x|11\rangle$. With $J$ the inclusion, take
$$
            K=R^\Gamma+\tfrac14[J(M_0-R_0)J^*]^\Gamma .
$$
Each two-level factor of $M_0$ is PSD, so its Schur remainder $M_0-R_0$ is PSD. This proves $K^\Gamma\succeq R$. The correction matters because the uncorrected $R^\Gamma$ can have generalized eigenvalue $-11/9$ relative to $P$, as in [Mishra and Senthilkumar, §5](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#5-universal-anchors).

[The polynomial check](pair_product.py) proves $P-K\succeq0$ and $P+K\succeq0$. Each 81-dimensional pencil splits into 19 components of size at most 15. After positive denominator clearing the program uses symmetric elimination with positive polynomial pivots. It proves their signs on $0<y<x<1$ by coefficient checks after substituting $x^r=u/(1+u)$, $y^r=x^r v/(1+v)$ for $r=1$ or $2$ after extracting monomials. The ranks are 72 and 81 respectively. Continuity covers the boundary since $D$ stays invertible. See [pivot data](pair_product.json) and [verification details](verification.md).

For one site take $K=R^\Gamma$. At $p=|0\rangle$, on $|00\rangle$ the operators $P-K,P+K$ give $0,1$. On $(|0j\rangle,|j0\rangle)$ for $j=1,2$ they give $\mathrm{diag}(0,1)$ and $\left(\begin{smallmatrix}2&-1\\-1&1\end{smallmatrix}\right)$ respectively. On the product of the two orthogonal complements they give $I-F$ and $I$. These blocks are PSD, as checked directly in [singleton.py](singleton.py). This proves the condition for singles and completes the tensor argument. The result extends to independent $t_i\in[0,1/2]$ by the slicing in §1. A slice of the reference vector remains a product of pairs and singles or vanishes, in which case the sliced matrix has rank at most one.

**Stability.** The [strengthened polynomial bounds](neighborhood.md) give an open neighborhood for products of full-rank pairs. With four sites, let $y_i$ be the ratio of smallest to largest Schmidt coefficient of each pair. A unit vector in either plane within Euclidean distance $\min(y_1^2,y_2^2)/2176$ of the normalized pair product also excludes a negative test at the endpoint.

## Scope

[Faisal’s revised preprint](https://arxiv.org/abs/2611.34921v2) reports NPT bound entanglement in every local dimension $d\ge3$. That existence result concerns other parameters. [Tomar's companion paper](https://www.mefyi.com/papers/werner-endpoint-inequality/) and the [four-copy Hermitian certificates](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes) cover other structured tests. Our endpoint condition allows different support planes and arbitrary internal entanglement in multiple disjoint pairs. It need not hold for a general plane. The interval $-1/2\le\alpha<-t_*$ remains unresolved here for unrestricted four-copy tests.
