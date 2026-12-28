# Certified four-qutrit neighborhoods of radius $1/6000$

28 December 2026. This improves the matrix-space result of [row-gap.md](row-gap.md). The check of the small matrix inequalities uses integers.

**Theorem.** Let $C_*$ be any normalized spin-wedge zero from the first section of [row-gap.md](row-gap.md). If $C$ is any complex four-qutrit matrix of rank at most two with $\|C\|_F=1$, then
$$
                \|C-C_*\|_F\le 1/6000\quad\Longrightarrow\quad q_4(1/2,C)\ge0 .
$$
A negative example must stay outside every such ball. This result leaves open the sign farther from the spin-wedge family. The parameter estimate on the full rank-two locus is a [separate calculation](sharp-five.md).

## 1. The qubit gap

Retain the notation $F,L,R,m,k,r,d,w,\mathcal U,H_*$ of the earlier note. Thus $F$ is a normalized vector on $k$ active qubits with column qubit $Q$, of marginal $I_Q/2$. Choose one active qubit $i$ and put $m=k-1$. First omit all spectator systems and stay inside the other $m$ qubits. Write the variation as $(X,\widehat U)$ and group $X,U$ into two rows of a tensor $G$ with the same shape as $F$. The hat denotes the antiunitary spin on the $m$ qubits and $Q$. Throughout take $\|G\|=1$. Write $S_j$ for a swap and $P_j^\pm=(I\pm S_j)/2$ on two replicas. Define
$$
 W=(I-S_Q)\prod_{j\ne i,Q}P_j^+,\qquad T=P_i^- W.
$$
The extra row has energy, and the center has area, given by
$$
 H_i(G)=\langle FG,W FG\rangle-\operatorname{Re}\langle GG,T FF\rangle,\qquad
 w_i=\tfrac12\langle FF,T FF\rangle.                                             \tag{1}
$$
Juxtaposition inside kets denotes tensor product. To verify (1), let $B(x,y)$ be the coefficient tensor of the determinant of the two rows evaluated on common covectors. The $I-S_Q$ factor contracts two determinants and the $P^+$'s symmetrize the other variables. The first term sums the four squared norms $\|B(x,y)\|^2$ with $x=L,R$ and $y=X,U$. The second is $2\operatorname{Re}\langle B(X,U),B(L,R)\rangle$, as in Section 3.1 of [spin-neighborhood.md](spin-neighborhood.md). This also proves $H_i\ge0$, including $d=0$ when the cross term vanishes.

Put $J=\operatorname{Tr}_{\ne i}|G\rangle\langle F|$, a two-by-two matrix. Orthogonality of $(X,\widehat U)$ to the two stacked center rows is equivalent to
$$
 J+E\bar J E^T=J+(\operatorname{Tr}J^*)I-J^*=0,\qquad
 E=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.                                        \tag{2}
$$
Indeed the first row gives $\langle L,X\rangle+\langle U,R\rangle=0$ and $\langle R,X\rangle-\langle U,L\rangle=0$. It also follows that $\|J\|^2+2\operatorname{Re}\det J=0$. These are real-linear conditions on $G$. The two stacked rows are orthonormal since $\|F\|=1$. Their entire complex span has zero energy by (1) or the determinant calculation. This remains true at $d=0$.

Write $\lambda_i$ for the minimum of (1) on the unit sphere subject to (2). The following three statements are verified in Section 3.
$$
\begin{array}{c|c|c}
 m&\text{additional hypothesis}&\text{bound}\\ \hline
 1&w_i\ge1/8 &\lambda_i\ge1/20\\
 2&w_i\ge1/16&\lambda_i\ge1/50\\
 3&\text{none}&\frac14\sum_{i=1}^4\lambda_i\ge1/2000
\end{array}                                                                    \tag{3}
$$
In the first two cases the required site exists by the Pauli estimate of [row-gap.md](row-gap.md). In the last case the $G$'s can differ at all four sites.

At a minimizing direction the real-linear operator associated to (1) sends $G$ to $\lambda_i G$. This is the unconstrained eigen-equation on the full real space because the directions removed in (2) belong to its kernel. In coordinates it is
$$
 Z=(\langle F|\otimes I)W|FG\rangle-(\langle G|\otimes I)T|FF\rangle
                   =\lambda_i G .                                                \tag{4}
$$
The second term in (4) follows from symmetry of $T|FF\rangle$ in the two replicas. For any tensor product $D$ of $I+S_j$ and $I-S_j$ on all $m+2$ qubits we have
$$
                 \operatorname{Re}\langle FG,D FZ\rangle
                  =\lambda_i\langle FG,D FG\rangle\ge0 .                         \tag{5}
$$
These inequalities supply the extra signs in the last line of (3).

## 2. The integer coordinates

Use three slots numbered 0,1,2. The two arrays of moments are expectations of permutation contractions of
$$
       A=|FFG\rangle\langle FFG|,\qquad B=|FFF\rangle\langle FGG|.
$$
Take the real part by averaging with the simultaneous complex conjugates. Average over permutations of the $m$ undistinguished physical qubits. For $m=3$ also average over the distinguished site, always with the same $F$ up to relabeling and with a minimizing $G$ at each choice. One may twirl both arrays by common independent Haar unitaries on the qubits since all permutation contractions are invariant. Use permutation matrices $P_p$ moving old slot $j$ to $p(j)$, so $P_p P_q=P_{pq}$. At an array $X$ the moment indexed by $p$ is $\operatorname{Tr}(P_p^T X)$, with one permutation at each local factor.

The class RowMom in row_moments.py identifies equal labels by permutations of identical slots on each side and by inversion on $A$. Its two families are numbered 0 and 1. The following relations are imposed.

* Signed alternation on three slots vanishes on a qubit.
* The last scalar equation of (2) uses a swap of slots 0 and 2 on all factors except $i$ in $A$, plus $I-S_i$ on slots 1 and 2 in $B$.
* If all sites except $Q$ fix slot 0, contracting its physical factors gives $I_Q/2$. For a nonfixed slot 0 at $Q$, delete 0 from that cycle and multiply the resulting moment by $1/2$.
* For the matrix equation in (2), tensor with $|FF\rangle\langle FG|$ on slots 1 and 2 and use all permutation contractions at $i$. On the other factors fix slot 0. The term $J$ has ket $GFF$, so premultiply the indexing permutations by $(02)$ to read it in $A$. The term $J^*$ has bra $GFG$, so postmultiply by $(01)$ to read it in $B$. For $(\operatorname{Tr}J^*)I$ first remove 0 from the cycle at $i$, with an extra factor 2 just when 0 was already fixed.
* In the site average at $m=3$, the marginal on slots 0 and 1 in $A$ is independent of $G$. Contractions of this marginal are invariant under all four physical site permutations.

With the normal moment $\nu=\operatorname{Tr}A=1$, the integer energy and area forms in the code are $2^{m+1}H_i$ and $2^{m+2}w_i$ or their averages. For (5), in the first term of (4) contract $D_{02}W_{12}$ against $A$, in the second $D_{02}T_{12}$ against $B$. The stored permutations follow the transpose convention, so multiply the local swap selected in $W$ or $T$ by the one selected in $D$, in that order. This is RowMom.eig with the default argument, scaled by $2^{m+1}$. There are 16 choices up to permutations of the three middle physical qubits for $m=3$.

## 3. Positive matrices and exact replay

Take the ordinary Gram matrix $A$, and the block Gram matrix of the stack of $FF\bar G$ and $FG\bar F$. The latter has the following three upper blocks expressed by reordering the ket indices 0,1,2 and bra indices 3,4,5 of the twirled arrays.

| Block | Array | Order |
|---|---|---|
| 00 | $A$ | 0,1,5,3,4,2 |
| 01 | $B$ | 0,1,5,3,4,2 |
| 11 | $A$ | 0,2,4,3,5,1 |

All the averages preserve these identities and preserve positivity. Use the local permutation expansion from [graded-four.md](graded-four.md) at dimension two on every factor. For clarity, the twirled array lies in the span of the permutation tensors by Schur–Weyl duality. Their one-qubit Gram has entries $2^{\#\mathrm{cycles}(p^{-1}q)}$. The function dual in rungs.py checks the Moore–Penrose equations for its inverse on its range, with denominator 144. Thus the reconstructed arrays from these permutation coefficients are exact. Apply the displayed index order, compress by the real matrices of frames in rungs.py on each local factor, and retain the principal indices listed in the data. Clearing the positive common denominator and dividing by the positive entry gcd preserves the signs. Only these particular compressions are needed. No claim that they are all possible tests is used.

For $c=20,50,2000$, respectively, verify_row.py checks an integer combination equal on the relation space to a positive integer multiple of
$$
                 2^{m+1}(c H-\nu).
$$
Here $H$ denotes the energy used for that line in (3). The scalar multipliers are nonnegative, on $\nu$ and either $2^{m+2}w_i-\nu$ for $m=1,2$ or the 16 scaled inequalities (5) for $m=3$. The matrix multipliers are positive definite by the signs of their exact characteristic polynomial coefficients. The verifier computes the nullspace of the relation matrix, checks dimension and containment, and checks the residual on every column by integer multiplication.

| $m$ | Moments | Remaining dimensions | PSD tests | Largest order | Residual |
|---|---:|---:|---:|---:|---:|
| 1 | 64 | 16 | 16 | 9 | 0 |
| 2 | 209 | 69 | 24 | 21 | 0 |
| 3 | 528 | 174 | 32 | 45 | 0 |

The $m=3$ numerical search without (5) had an optimum about $-0.00039318$ in the relaxation, which by itself would give no gap. Adding (5) gave about $0.00050646$. Only the independent integer verification for $1/2000$ is used.

## 4. From the qubit gap to all row directions

Fix a site supplied by (3), writing $g_i=\lambda_i$. Still omit the spectators. The sector inside the other qubits has the claimed gap $g_i$ on the complement of the center rows. Consider a sector with $h\ge1$ of the $m$ sites outside their qubits. By the outside-sector calculation in [row-gap.md](row-gap.md), its form dominates $1-2^{-h}$ times its diagonal part $D_0$. When $h$ is odd the cross term in fact vanishes. The coefficient
$\det(L_a,R_b)-\det(R_a,L_b)$ is symmetric in $a,b$, while the contracted spin $E^{\otimes h}$ is skew.

For either diagonal part, replace the missing qubit indices of a variation by a uniformly random computational basis word of length $h$, to regard it as an inside variation with only one of the two entries $X,Y$ nonzero. Its expected squared projection on the two center rows is at most $2^{-h}$ times its squared norm. Indeed for $X$ the two rows against which one projects are $L,R$ of total norm squared one, and one averages over $2^h$ disjoint slices. The same holds for $Y$. Its expected inside energy is $(3/4)^h$ times the corresponding outside diagonal energy. This follows from (1), or the coefficient norm of the determinants, since on each missing qubit the average contraction of $P^+$ with $I/2$ in one slot is $3I/4$ in the other. Therefore
$$
 D_0\ge (4/3)^h(1-2^{-h})g_i(\|X\|^2+\|Y\|^2).
$$
For $h=1$ this already gives $2g_i/3$ for the full sector. For $h\ge2$, $(4/3)^h(1-2^{-h})^2\ge1$.

In the presence of spectators use the positive metric argument of [row-gap.md](row-gap.md). Its two separate diagonal bounds on the active space are $3^{-m}w_i$, and the entire estimate costs a factor $2^{-r}$. Thus with $k=2,3$ the gap is at least $2^{-r}\min(3^{-m}w_i,2g_i/3)$. With $k=1$ the earlier direct bound is $1/(4\cdot 8)$. With $k=4$ there are no spectators. Combining all four cases gives the uniform estimate at the selected site
$$
              H_*(Z)\ge g\,\operatorname{dist}(Z,\mathcal U)^2,
                    \qquad g=1/3000 .                                          \tag{6}
$$

## 5. The radius

Follow Section 3 of [row-gap.md](row-gap.md), with $\epsilon=\|C-C_*\|\le1/6000$, projection $P$ onto a two-plane containing the range of $C$, and $A,A_*$ scaled isometries oriented by polar decomposition. Then $B=\sqrt2 C^*A$, $B_*=\sqrt2 C_*^* A_*$. Set $x=\|(I-P)C_*\|$, $a=\|A-A_*\|,\ b=\|B-B_*\|$ and $\delta=\sqrt{a^2+b^2}$. For the principal cosines $c_j$,
$$
 2x^2=\sum_j(1-c_j^2),\qquad a^2=\sum_j(1-c_j)
                  \le\frac{2x^2}{1+\sqrt{1-2\epsilon^2}} .
$$
Also
$$
 b\le \sqrt{\epsilon^2-x^2}+2x^2 .
$$
Indeed $\|\sqrt2(C-C_*)^*A\|=\|P(C-C_*)\|$ and $\|\sqrt2 C_*^*(A-A_*)\|=(\sum_j(1-c_j)^2/2)^{1/2}\le2x^2$ by polar alignment. Consequently $\delta\le1.001\epsilon$, using $2/(1+\sqrt{1-2\epsilon^2})\le1.000001$.

For a unit variation $Z=(X,Y)$ put $u=\|X\|,\ v=\|Y\|$. The change in the sum of the $X$ diagonal terms of $H$ is at most $u^2(\sqrt2 b+b^2)$. In fact $\sum_j\|XB_{*,j}^*\|^2=u^2/2$ by the scaled isometry, and the analogous sum with the difference is at most $u^2 b^2$. The lower-copy operator has norm one. The $Y$ terms have the bound $v^2(\sqrt2 a+a^2)$. In the mixed term the change is at most $uv(a+b+ab)$, using Cauchy–Schwarz in the row sums defining the partial trace. Hence
$$
    |H_{A,B}(Z)-H_*(Z)|\le\tfrac74\delta+\tfrac32\delta^2 .
$$
The sum of squares of the two linear coefficients is $2+2\sqrt2\,uv-2u^2v^2\le3$.

Choose a stacked row $Z$ orthogonal to both center rows by rotating the local qutrit basis. This row has norm at most $\delta$. As in [row-gap.md](row-gap.md), the remaining square has nonnegative form by the [three-copy result](../verification.md). Including the correction $-q'(XY^*)/2$ in the row identity now gives
$$
 q_4(C)\ge 2\left(\frac1{3000}-\frac74\delta-\frac{13}{8}\delta^2\right)\|Z\|^2 .
$$
The bracket exceeds $1/25000$. This proves the theorem.

## Reproduction

Extract [row-certificate-verification.zip](row-certificate-verification.zip). Run the following check with assertions enabled, Python, NumPy and python-flint.

    python -B verify_row.py

It uses only rungs.py, row_moments.py and the three row*.json.gz files. It verifies the integer identities, signs and the rational arithmetic for the final radius. The independent three-copy theorem used on the retained square is also [Tomar's Theorem 1.2](https://hexagonmath.org/pdf/2611.00464v1#page=2). The transcript is verify_row.log.

Optional numerical controls use NumPy. Run row_moments.py, check_row_eig.py and check_row_full.py to compare the permutation indices, the differentiated expressions, sector bounds and polar estimates with physical calculations. The respective logs record the checks. The full-space control had its two upper-bound comparisons corrected before the final run. This script is separate from the integer replay. The optional search in round_row.py uses SciPy and Clarabel, writes in work and is unnecessary for verification.
