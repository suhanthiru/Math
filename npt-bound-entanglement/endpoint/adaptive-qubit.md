# Adding a site supported on a local plane

28 December 2026. An analytic result for arbitrary copy counts and complex operators of rank at most two.

Use $t=-\alpha$ and put
$$
 q_n(t,C)=\sum_{J\subseteq[n]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2,
 \quad p=\|C\|_F^2,\quad l=\|C\|_1^2,\quad
 \Delta=2p-l=(\sigma_1-\sigma_2)^2 .
$$
The 1-norm is the trace norm. Pad the singular values by zeros. Call a site **restricted** if its local space has a plane $E$ such that either the range or the co-range of $C$ is in $E\otimes R$, where $R$ comprises the remaining sites. The choice of side can vary from site to site. One-dimensional supports are allowed.

**Theorem.** Suppose at most two sites are unrestricted. At every $0\le t\le1/2$ and every $n\ge1$,
$$
                    q_n(t,C)\ \ge\ (1-t)^{n-1}(p-tl).                \tag{1}
$$
The coefficient is sharp at every singular-value ratio. Take a positive two-level matrix on one site and unit rank-one projectors on the other sites. All dimensions can be arbitrary finite integers at least two.

For qutrits with at most three unrestricted sites and $n\ge3$,
$$
                q_n(1/2,C)\ \ge\ \frac{16}{17}\,2^{-n}\Delta .       \tag{2}
$$
With at most four unrestricted qutrit sites and $n\ge4$, even without assuming positivity at the four-copy endpoint,
$$
 \begin{split}
 q_n(1/2,C)&\ge -\frac{113}{4565000000}\,p,\\
 q_n(0.4999999,C)&> 2\cdot10^{-10}(2\cdot10^{-7})^{n-4}p
                         \qquad (p>0).                             \tag{3}
 \end{split}
$$
The last line also implies nonnegativity for smaller nonnegative $t$. These conclusions have support hypotheses and do not establish the unrestricted four-copy endpoint.

Equation (1) is the bound proposed for general qutrits in [Mishra and Senthilkumar, Section 9, conjecture TN](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1224). Their [slice test](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1573-L1580) reports a numerical failure for a uniform spherical average. The proof below chooses two of the three measurement bases from the singular vectors.

## 1. Slices and a trace estimate

Take a balanced singular factorization $C=AB^*$, with
$A^*A=B^*B=S=\operatorname{diag}(a,b)$, $a=\sigma_1,b=\sigma_2$, and $s=a+b=\sqrt l$. At the new site define
$$
 A_u=(u^*\otimes I_R)A,\quad B_v=(v^*\otimes I_R)B,\quad
 C_{uv}=A_u B_v^*,\quad M_u=A_u^*A_u,\quad N_v=B_v^*B_v .
$$
For these two-column factors,
$$
 \Delta(C_{uv})=\operatorname{Tr}(M_uN_v)-2\sqrt{\det M_u\det N_v}.
                                                                    \tag{4}
$$
This follows from the sum and product of the two squared singular values.

Write $\tau=\|\operatorname{Tr}_{\rm new} C\|_F^2$ and use any common orthonormal basis at the new site. Then
$$
           D=\sum_{i,j}\Delta(C_{ij})\ \ge\ p+\tau-l.                \tag{5}
$$
Indeed put $R_A=\sum_i A_iA_i^*$, $R_B=\sum_i B_i B_i^*$,
$c_A=\sum_i\sqrt{\det M_i}$, $c_B=\sum_i\sqrt{\det N_i}$.
For positive semidefinite matrices the function
$f(H)=\sqrt{(\operatorname{Tr}H)^2-\|H\|_F^2}$ is superadditive.
To see this use
$$
 \operatorname{Tr}(XY)+f(X)f(Y)
 \le \|X\|_F\|Y\|_F+f(X)f(Y)
 \le \operatorname{Tr}X\operatorname{Tr}Y
$$
and expand $f(X+Y)^2$. Thus $2c_A^2\le l-\operatorname{Tr}R_A^2$ and likewise for $B$, since $A_iA_i^*$ and $M_i$ agree on nonzero eigenvalues. Moreover
$$
 \tau=\sum_{ij}\operatorname{Tr}(A_i^* A_j B_j^* B_i)
 \le \tfrac12\sum_{ij}(\|A_i^* A_j\|_F^2+\|B_j^* B_i\|_F^2)
 =\tfrac12(\operatorname{Tr}R_A^2+\operatorname{Tr}R_B^2).
$$
Now $D=p-2c_Ac_B$, and $\tau+2c_Ac_B\le l$. This proves (5) in any local dimension.

We will also use $D\ge\Delta(C)$. More generally for a partition into orthogonal groups of columns $C_j$, $l(C)\ge\sum_j l(C_j)$ since $CC^*=\sum_j C_jC_j^*$ and $l(C)=p(C)+\sqrt2 f(CC^*)$. Apply the same inequality to adjoints to split rows. Consequently $\Delta$ is subadditive and $p-tl$ is subadditive for $t\ge0$ under any sequence of these splits. Each has a nonnegative value on rank at most two for $t\le1/2$.

## 2. An adaptive decomposition on a qubit

First assume both sides at the new site lie in a common two-dimensional space. Choose an orthonormal eigenbasis $z_0,z_1$ of
$\rho=\operatorname{Tr}_R(AA^*+BB^*)$. Use these three bases:
$$
 \mathcal Z=(z_0,z_1),\qquad
 \mathcal X=((z_0\pm z_1)/\sqrt2),\qquad
 \mathcal Y=((z_0\pm i z_1)/\sqrt2).
$$
Let $\sum_{\perp}$ run over the two ordered pairs of distinct vectors in each basis. On the local matrix space the following is an identity of quadratic forms:
$$
       I-\tfrac12|\Omega_2\rangle\langle\Omega_2|
       =\tfrac12\sum_{\perp}|u\bar v\rangle\langle u\bar v|,
       \qquad \Omega_2=\sum_i z_i\otimes\bar z_i.                    \tag{6}
$$
In each basis the ordered pair of matrix units spans the orthogonal complement to the identity and its diagonal Pauli matrix. The three Pauli matrices are mutually orthogonal and span the traceless subspace.

The key estimate is
$$
                  \tfrac12\sum_{\perp}\Delta(C_{uv})
                       \ \ge\ \tfrac12\Delta(C).                    \tag{7}
$$
In either $\mathcal X$ or $\mathcal Y$, every $u$ has $\langle u,\rho u\rangle=s$, so the complementary $v$ gives $m=\operatorname{Tr} M_u=\operatorname{Tr}N_v$. By (4) and the arithmetic-geometric mean,
$$
 \Delta(C_{uv})\ge\operatorname{Tr}(M_uN_v)-\det M_u-\det N_v
            =\tfrac12\|M_u+N_v-mI_2\|_F^2 .
$$
Adding the matrices inside the norm for the two orders gives $2S-sI_2$ of squared norm $2\Delta(C)$. The sum of the two $\Delta(C_{uv})$ is at least $\|2S-sI_2\|_F^2/4=\Delta(C)/2$. Use both bases and discard the nonnegative terms from $\mathcal Z$. This proves (7), including singular factors.

## 3. Propagating a lower bound

For a qubit site, combine ordinary block slicing with weight $1-2t$ and (6) with weight $2t$. This represents the local form $I-t|\Omega_2\rangle\langle\Omega_2|$ exactly. Thus the weighted sum of the lower-copy $q$'s equals $q_n(t,C)$. The weighted sum of $p$'s is $p-t\tau$. By (5) and (7) the weighted sum of $\Delta$'s is at least
$(1-2t)(p+\tau-l)+t\Delta$.

If the lower-copy bound on the slices is $q_{n-1}(t,X)\ge k(p(X)-t l(X))$ with $k\ge0$, use $p-tl=(1-2t)p+t\Delta$. The resulting bound divided by $k$ for $k>0$ is
$$
   (1-2t)(p-t\tau)+t[(1-2t)(p+\tau-l)+t\Delta]
                 =(1-t)(p-tl).                                    \tag{8}
$$
For $k=0$ nonnegativity propagates immediately. At the endpoint a lower bound $c\Delta$ propagates to $c\Delta/2$ by (7).

If just the range lies in $E\otimes R$, use the same plane for the first two columns and rows of local blocks. Write $K$ for this square compression, and let $i=1,2$, $j>2$ index the other blocks. Then
$$
 q_n(t,C)=q_n(t,K)+\sum_{i=1,2;\ j>2}q_{n-1}(t,C_{ij}).
$$
The extra blocks have zero local trace and orthogonal local matrix units. The column split followed by row splits in Section 1 permits adding all the lower bounds, using $1-t\le1$. For co-range support take adjoints. Restriction on each remaining site is inherited by all compressions and slices. The SVD and measurement bases may be chosen anew on each slice.

Iteration gives (1) from the elementary one-site bound or [Proposition 28 for two sites in arbitrary dimensions](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1379-L1410). Equation (2) uses the [three-site certificate](trace-bound.md) with $c=2/17$.

For (3) use the [four-site bounds](two-extra-cuts.md). At every restricted step the separable decomposition has total squared slice norm $p-t\tau$ between $(1-2t)p$ and $p$. Indeed only two diagonal blocks can contribute to the trace. This preserves a lower bound $-\epsilon p$, and multiplies a positive coefficient of $p$ by at worst $1-2t$. For $0\le t<T=0.4999999$, one can use the same restricted decomposition inductively from the four-copy interval.

## Checks and dependencies

The analytic transfer uses no computation. Run `python -B check_adaptive.py` for deterministic numerical checks of the slice identities. The input for (2) has a separate exact integer verification in [the three-site proof](trace-bound.md). The input for (3) requires both [the five-replica proof](five-replica-bound.md) and [the supplementary tests](two-extra-cuts.md), under the arithmetic assumptions in [replay-five.md](replay-five.md).
