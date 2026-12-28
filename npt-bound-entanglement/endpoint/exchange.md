# Certified exchange bounds for a stationary qutrit slice

28 December 2026. This comparison uses a 50-variable quadratic calculation at the distinguished qutrit only. Its exact certificate is exchange.txt. The conclusions are necessary conditions, including for a hypothetical four-copy first zero.

## 1. Statement

Let $R$ be a Hermitian operator on $\mathbb C^3\otimes\mathbb C^3$ with
$$
 \langle xy,R(xy)\rangle\ge0\quad \text{for all }x,y,\qquad
 \operatorname{Tr}_2 R=\operatorname{Tr}_2(FRF)=\mu,\quad
 \operatorname{Tr}_2(RF)=(2+s)\mu.
$$
The notation $xy$ denotes $x\otimes y$, and $F$ swaps these qutrits. These are the block positivity and filter equations of [resolved-minors.md](resolved-minors.md) for the partial transpose of the lower-copy Gram matrix at a stationary zero. They hold at arbitrary copy count given positivity one copy below, with $s=1/t-2$. Put
$$
 S=\operatorname{Tr}R,\quad P=S^2-2\operatorname{Tr}\mu^2,\quad
 D=S^2-\operatorname{Tr}R^2,\quad
 v=\left\|\tfrac{I+F}2 R \tfrac{I-F}2\right\|_F^2 .
$$

**Theorem.** If $s=0$ then
$$
             \boxed{\quad 9v\le P,\qquad
                 7D+42v\le15P,\qquad 40D+160v\le81P .\quad}       \tag{1}
$$
In particular the coefficient $1/6$ in the bound on $v/P$ from [resolved-minors.md, Eq. (3)](resolved-minors.md) can be decreased to $1/9$. If equality holds in any of (1), either $S=0$ and $R=0$, or $R=\tfrac S2(\Pi\otimes\Pi)F$ for a rank-two projection $\Pi$.

For $s\ge0$ the three inequalities remain valid after making the replacements
$$
 P\longmapsto (1+s)^2P,\qquad
 D\longmapsto D+(2s+s^2)(S^2+P)/2,\qquad v\longmapsto v.           \tag{2}
$$
For this extension choose an eigenbasis of $\mu$ with eigenvalues $m_i$, set $B=\sum m_i |ii\rangle\langle ii|$ and use $R'=(R+sB)/(1+s)$. It satisfies the equations at zero with the same marginals and has exchange norm squared $v/(1+s)^2$. Since $0\le R_{ii,ii}\le m_i$, we have $\operatorname{Tr}RB\le\operatorname{Tr}\mu^2$. Thus $(1+s)^2 D'\ge D+(2s+s^2)(S^2-\operatorname{Tr}\mu^2)$, proving (2). This extension concerns the necessary slice tests. No higher-copy positivity is assumed apart from the lower-copy input for applying them.

## 2. Coordinates at $s=0$

Use simultaneous unitary conjugation to diagonalize $\mu$, and order the weights $m_0\ge m_1\ge m_2$. The weights are nonnegative by block positivity. Write $\Delta=m_0-m_1,\ r=m_2$. For distinct $i,j,k$ put $t_k=(R_{ij,ij}+R_{ji,ji})/2$, $T=\sum_k t_k,\ d_i=m_i-T+t_i$. The following ten quantities are nonnegative.
$$
 S,\quad\Delta,\quad S-3r-\Delta,\quad r,\quad t_0,\ t_1,\ t_2,\quad
 r-t_2-\Delta+t_0-t_1,\quad r-t_2+\Delta-t_0+t_1,\quad
 r-t_0-t_1-2t_2.                                                   \tag{3}
$$
The third is $2(m_1-r)$. The last three use [stationary-slices.md, Eqs. (7) and (8)](stationary-slices.md) at $s=0$, with indices shifted down by one and overall scale restored. That proof uses precisely the block positivity and the linear equations imposed here. For $S=0$ all product-vector values have mean zero and vanish by continuity, forcing $R=0$.

The following describes the real basis used by exchange_basis.py. Let $s_{ij}=|ij\rangle+|ji\rangle$ for $i\ne j$, $s_{ii}=|ii\rangle$, and $a_{ij}=|ij\rangle-|ji\rangle$. The part on the six real coordinates $S,\Delta,r,t_0,t_1,t_2$ is
$$
 \sum_k \left[d_k |kk\rangle\langle kk|
 +\bigl(c_k/2+t_k\bigr)s_{ij}s_{ij}^*
 -(c_k/2)a_{ij}a_{ij}^*\right],\qquad
 c_k=S/2-m_k,\quad (i,j,k)\text{ cyclic}.
$$
It realizes the indicated marginals and diagonal averages. The other coordinates are Hermitian combinations of the following lists of real matrices. Write $D_{ij,kl}=s_{ij}s_{kl}^T$. For a triple $i,j,k$, define $C_{ijk}$ by summing $|ab\rangle a_{c+1,c+2}^T$ over all distinct permutations $(a,b,c)$ of that triple, with additions modulo three. For each $i<j$, let $k$ be the remaining index. Use these five lists per pair.
$$
 \begin{gathered}
  (D_{ii,ij}-D_{ik,jk},\ D_{ij,jj}-D_{ik,jk}),\quad
  (D_{ii,jj}),\quad (D_{kk,ij}),\\
  (C_{iik},\,C_{jjk}^T),\quad (C_{kkk}).
 \end{gathered}
$$
For each list $B_l$, use the terms $z_l B_l+\bar z_l B_l^T$ with a vector $z$ of complex coefficients. Finally use the real and imaginary coordinates on $C_{012}$ separately. All these additional terms have zero contribution to the diagonal variables. For $C_{012}$ the diagonal values in opposite orders cancel.

For completeness the basis is verified by exact modular ranks in audit_exchange.py. The linear constraints on Hermitian $9\times9$ matrices, including diagonality of $\mu$, have rational rank at least 31 because the test finds that rank modulo 101. The 50 given basis elements solve all constraints and are linearly independent modulo 101. The two ranks sum to 81, so the basis is exhaustive. The code uses $4R$ and separates real and imaginary parts to keep its entries integral.

## 3. Quadratic reduction and positive tests

Average under simultaneous diagonal unitaries, entrywise conjugation and $R\mapsto FRF$. These preserve the hypotheses, the ordering, and the targets. In each of the five lists above the phase characters on the complex coefficients are common to the list, with weights
$$
 e_i-e_j,\qquad 2(e_i-e_j),\qquad 2e_k-e_i-e_j,\qquad
 e_i-e_j,\qquad 2e_k-e_i-e_j ,
$$
respectively. The final two lists have odd exchange parity, the first three even. Distinct lists of a given parity have distinct nonzero characters even up to sign. Thus each list contributes a single real symmetric matrix of quadratic moments, identical on its real and imaginary coordinates, with the mixed terms killed by conjugation. The diagonal variables have one six-by-six real moment matrix. The last two scalar coordinates on $C_{012}$ have zero character, odd parity, and opposite conjugation signs. This accounts for $21+3(3+1+1+3+1)+2=50$ entries. Call this vector $w$.

The certificate uses these 81 positive semidefinite matrices, linear in $w$.

* Use the diagonal moment matrix after deleting the first coordinate $S$, and each of the 17 other moment matrices, including scalars.
* Take the 44 products of different entries of (3) except the product of the first and third. All of these vanish at $r=\Delta=t_0=t_1=t_2=0$.
* For each of the 19 triples $x\in\{0,1,2\}^3$ of gcd one, put $K(x)=(x^*\otimes I)R(x\otimes I)$. Use the average of
$$
     W^*[(4K(x))\otimes(4K(x))] W,\qquad
            W=[a_{12},a_{20},a_{01}].
$$
These matrices are PSD by block positivity. Their entries are integral linear combinations of $w$. For a separate verification, audit_exchange.py computes each matrix directly before the reduction on all $50\cdot51/2=1275$ quadratic monomials. It keeps products of two entries precisely when their phase weights sum to zero, explicitly sums the two exchanges, and uses the real part for conjugation. The resulting coefficients agree exactly, including scale.

Denote these matrices by $B_j(w)$. A line of exchange.txt has integers $a,b,c,d$, with $d>0$, then 202 integers giving symmetric matrices $H_j$ by lower triangle in row order. check_exchange.py checks every $H_j\succ0$ by positive-pivot elimination with integer scaling. On all 50 coordinates it verifies
$$
   \sum_j \operatorname{Tr}(H_j B_j(w))
                     =256d(aP-bD-cv).
$$
The triples $(a,b,c)$ are $(1,0,9),(15,7,42),(81,40,160)$. This proves (1). All moment matrices in the first bullet must vanish at equality because their multipliers are positive definite. Thus all coordinates of the original matrix except $S$ are zero. The displayed diagonal formula is then $R=(S/2)(\Pi\otimes\Pi)F$ with $\Pi$ the projection onto the first two basis vectors.

## 4. Replay and scope

Use Python and NumPy with assertions enabled. The analytic input is the scalar lemma cited in (3).

    python -B check_exchange.py
    python -B audit_exchange.py

The two logs record 243 positive-definite checks, three zero residual vectors and the separate rank and monomial comparisons. The small operations use signed 64-bit integers. To bound the arithmetic, the basis for $4R$ has 50 real columns with entry magnitudes at most 8. Contracting two coordinates of a basis element at a grid point costs at most $9\cdot4\cdot8=288$ per component. Even summing $50^2$ such products with $3^4$ choices in exterior contraction, 81 phase classes, both exchanges and both real products leaves a bound below $6\cdot10^{12}$. The other small calculations fit the same bound. Final coefficient sums, determinants by elimination and certificate weights use unbounded Python integers.

The optional script build_exchange.py uses SciPy, Clarabel and python-flint to generate multipliers, rounds, and solves a rational linear system for a correction. It is unnecessary for verification. The proof does not rely on the numerical optimizer status.

These necessary conditions leave the unrestricted four-copy endpoint open.
