# Excluding a single dominant site on either side

28 December 2026. This is an explicit one-sided exclusion in plane space. It uses only three-copy nonnegativity for its four-copy conclusion. It is independent of the large five-replica calculation.

Take a two-plane $V$ on $n$ qutrits and any frame $A$ with $A^*A=I_2/2$ and range $V$. Write $a$ for the unit vector with the column qubit $Q$ appended. As in [single-swap.md](single-swap.md), let
$$
         w_i=\|P_i^-P_Q^-\prod_{j\ne i}P_j^+a^{\otimes2}\|^2
$$
where the product is over physical sites and $P^\pm$ are the symmetric and alternating projections. These quantities depend only on $V$.

**Four-copy theorem.** Each of the following conditions suffices for $q_4(C)\ge0$ for every $C$ with range in $V$. The opposite plane can be arbitrary.

* At some site $i$, $\sum_{j\ne i}w_j\le1/18000$.
* At some site $i$, the largest eigenvalue of the $i,Q$ marginal of $a$ is at least $1-1/2800$.
* At some site the relative error $r$ defined in Section 1 is at most $19/1000$.

Thus any negative rank-two witness must violate all three tests on **both** planes, by adjunction. In particular even the second largest $w_i$ must exceed $1/54000$ on each plane. The proof applies to a plane containing the range in case of smaller rank.

## 1. Error of a maximally entangled local pair

Use $q_n(C)=\langle C,M_n(C)\rangle$ with $M_n=(\mathrm{id}-\operatorname{Tr}(\cdot)I_3/2)^{\otimes n}$ and $b_n(C,D)=\langle C,M_n(D)\rangle$, conjugate linear in the first argument. Choose a distinguished site with local levels $1,2,3$. For a spectator vector $s$ on the other $m=n-1$ sites set
$$
                   L(s)_{j\alpha}=\delta_{j\alpha}s/\sqrt2,
                       \qquad \alpha=1,2,\quad j=1,2,3 .
$$
Thus entries here are vectors on the remaining sites. Choose a local unitary basis maximizing $\|s\|$ for $s=(A_{11}+A_{22})/\sqrt2$. Decompose
$$
 A=L(s)+U,\qquad U_{11}+U_{22}=0,\qquad
 a_1=\|U\|_F,\quad s_0=\|s\|,\qquad r=a_1/s_0.
$$
This is the least squared error to the indicated tensors, expressed as a relative norm. At the maximum, rotating level 3 toward either of 1 and 2 with arbitrary complex phase gives
$$
                         \langle s,U_{3\alpha}\rangle=0.              \tag{1}
$$
All these constraints concern $A$ alone.

Write $1-e=\lambda_{\max}(\rho_{iQ})$. Projection onto a leading unit spectator Schmidt vector leaves a three-by-two matrix $F$ with $F^*F\preceq I/2$, $\operatorname{Tr}F^*F=1-e$. A local basis can match its polar isometry. Thus when $e<1/2$
$$
 s_0^2\ge\frac{(\sigma_1(F)+\sigma_2(F))^2}{2}
      \ge\frac{1-e+\sqrt{1-2e}}2,\qquad
                 r^2\le \frac e{1-2e}.                             \tag{2}
$$
For the last bound, $\sqrt{1-2e}\ge(1-2e)/(1-e)$ gives $a_1^2\le e/(1-e)$. In particular $e\le1/2800$ suffices for $r\le19/1000$.

For four sites the recurrence in [single-swap.md](single-swap.md) gives $4\sum_{j\ne i}w_j\ge(5/8)(1-b_i)$, with $b_i=1/2-\operatorname{Tr}\rho_i^2+\operatorname{Tr}\rho_{iQ}^2$. Here
$\operatorname{Tr}\rho_i^2\ge\tfrac12\operatorname{Tr}\rho_{iQ}^2$. Indeed each pure state on $i,Q$ has marginal purity at least $1/2$, and all cross terms for a spectral decomposition have nonnegative trace. Consequently
$$
 1-b_i\ge (1-\operatorname{Tr}\rho_{iQ}^2)/2
                      \ge \max(e/2,e(1-e)).
$$
The first condition in the theorem implies $1-b_i\le d=32/(5\cdot18000)$, so $e\le d/(1-2d)<1/2800$.

## 2. Controlling the opposite factor

The rest of the proof works for $n\ge2$ under the hypothesis $q_m\ge0$ on matrices of complex rank at most two. For four sites this is [Tomar's Theorem 1.2](https://hexagonmath.org/pdf/2611.00464v1#page=2). Write primes for $m$-site forms. Put
$$
       \nu=2^{-m}, \qquad
       P=\prod_{\ell=1}^m (I-F_\ell/2)\succeq\nu I
$$
where $F_\ell$ swaps the two copies of physical site $\ell$. We use $\|M_n\|=1$, $M_n\succeq-I/2$ on matrix space, and
$b'(uv^*,xy^*)=\langle u\otimes y,P(x\otimes v)\rangle$. The latter identity follows by expanding the swaps. The form $b'$ obeys Cauchy–Schwarz on any two dyads since their span has rank at most two. It also does so on a linear family of products with one fixed two-column factor.

If any $AB^*$ has negative value, take $B$ minimizing $q_n(AB^*)$ on its unit sphere. This is a Hermitian eigenvector at a negative eigenvalue. In the chosen basis write
$$
 B=L(t)+D,\quad D_{11}+D_{22}=0,\quad b_1=\|D\|_F,\quad t_0=\|t\|.
$$
In this section $A_0=L(s), B_0=L(t)$ and the four matrix products are
$$
       S=A_0B_0^*,\quad L=A_0D^*,\quad R=UB_0^*,\quad T=UD^* .
$$
Set $V^2=\sum_{j,\alpha}q'(U_{j\alpha}t^*)$, $W^2=\sum_{j,\alpha}q'(sD_{j\alpha}^*)$. Here the scalar $V$ is local to this calculation. Then
$$
     V\le a_1t_0,\qquad W\ge\sqrt\nu\,s_0 b_1,\qquad
     q_n(L)=W^2/2,\quad q_n(R)=V^2/2.
$$
The last two matrices have zero distinguished-site trace. Also $M_n(S)$ has just one block in position $33$, equal to $-M'(st^*)/2$. This gives $b_n(S,L)=b_n(S,R)=0$ and
$$
       |b_n(S,T)|+|b_n(L,R)|\le VW/2.                               \tag{3}
$$
For $S,T$ use Cauchy–Schwarz in $P$ on the terms with $j=3$ in $V,W$. For $L,R$ only the $2\times2$ retained square contributes. There use the two-dyad inequality on $sD_{kj}^*, U_{jk}t^*$, each scaled by $1/\sqrt2$, and then sum by Cauchy–Schwarz. The two parts use disjoint terms in $V^2,W^2$.

There are also bounds
$$
      |b_n(L,T)|\le W a_1b_1/\sqrt2,\qquad
      |b_n(R,T)|\le V a_1b_1/\sqrt2.                               \tag{4}
$$
For the first, sum over blocks. The two terms have the common right factor $D_k^*$ in each block. Apply the fixed-factor inequality, then Cauchy–Schwarz and $\sum_{j,k} q'(U_jD_k^*)\le a_1^2 b_1^2$. For the second use the common left factor.

Put $x=r/\sqrt\nu$. Assume $\ell=1-2\sqrt2 x-x^2>0$. By (4),
$$
 q_n(AD^*)\ge \tfrac12 W^2-\sqrt2 W a_1 b_1-\tfrac12 a_1^2 b_1^2
                       \ge \tfrac12\ell W^2.
$$
By (3) and (4), $|b_n(AB_0^*,AD^*)|\le VW(1+\sqrt2 x)/2$. The minimizing equation tested on $D$ gives
$$
 q_n(AD^*)+\operatorname{Re} b_n(AB_0^*,AD^*)=q_n(AB^*) b_1^2\le0 .
$$
This shows $t_0>0$ and
$$
             b_1/t_0\le u=x(1+\sqrt2 x)/\ell .                       \tag{5}
$$
If $W=0$ then $D=0$ and the same conclusion holds directly.

## 3. Keeping the two good levels

Let $X=U_3,\ Y=D_3$, $p=\|X\|_F,\ q=\|Y\|_F$. Write
$$
  f^2=\frac{\sum_\alpha q'(X_\alpha t^*)}{p^2t_0^2},\qquad
  g^2=\frac{\sum_\alpha q'(sY_\alpha^*)}{s_0^2 q^2}.
$$
They lie in $[\nu,1]$. Zero rows may be handled directly since the mixed term then vanishes. By (1) the stacked vectors $(X_\alpha\otimes t)_\alpha$ and $(s\otimes Y_\alpha)_\alpha$ are orthogonal. Subtract $\nu I$ from $P$ and apply Cauchy–Schwarz to obtain
$$
   |b'(XY^*,st^*)|\le p q s_0 t_0\sqrt{(f^2-\nu)(g^2-\nu)}
                           \le p q s_0 t_0(fg-\nu).                  \tag{6}
$$
The last step follows by squaring, with difference $\nu(f-g)^2$.

For the two retained rows, $T_0=\sum_{j=1}^2 A_jB_j^*=st^*+\sum_{j=1}^2 U_jD_j^*$, because both perturbations are traceless there. Hence (6) gives
$$
               |b'(XY^*,T_0)|\le p q s_0 t_0(fg-\nu+ru).
$$
For $\sqrt2\max(r,u)\le\sqrt\nu$, the triangle inequality for the fixed-factor seminorms gives
$$
 \sum_{j=1}^2 q'(X B_j^*)\ge\tfrac12 p^2 t_0^2(f-\sqrt2 u)^2,\qquad
 \sum_{j=1}^2 q'(A_j Y^*)\ge\tfrac12 q^2 s_0^2(g-\sqrt2 r)^2.
$$
For example the norm of the first perturbation is at most $p b_1$. The sum of these lower bounds dominates $|b'(XY^*,T_0)|$ whenever
$$
                          \sqrt2(r+u)\le \nu ,                       \tag{7}
$$
since $(f-\sqrt2u)(g-\sqrt2 r)\ge fg-\sqrt2(r+u)+2ru$. Condition (7) also ensures the condition on $\max(r,u)$.

Finally $q_n(AB^*)$ is the value on the retained square, plus the two sums just bounded, minus $\operatorname{Re}b'(XY^*,T_0)$, plus $q'(XY^*)/2$. The retained square is nonnegative by the qubit decomposition in Section 3 of [mixed-wedge.md](mixed-wedge.md) and the lower-copy hypothesis. All remaining terms together are nonnegative, contradicting the assumed negative minimum.

For four copies $\nu=1/8$. At $r\le19/1000$, (5) gives $u\le69/1000$, and (7) follows with margin at least $677/1250000$ using $\sqrt2<1.4143$. This proves the theorem. For any $n\ge2$, a sufficient condition under the stated lower-copy hypothesis is $r\le\nu^{3/2}/4$. Indeed $x\le\nu/4\le1/8$, so $u/\nu<47/100$, $r/\nu\le\sqrt2/8$, and (7) holds.

## 4. Checks

Run check_dominant.py with NumPy and the four imported check modules in this directory. The script checks the rational constants, the matrix expansions, projected inequalities and minimizing eigenvector equations on one or more examples of each tested size. There are 42 cases on two to four sites in check_dominant.log. The checks require no negative input and play no role in the algebraic proof.
