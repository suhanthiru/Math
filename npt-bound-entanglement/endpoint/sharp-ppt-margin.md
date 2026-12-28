# Sharp Schmidt-rank-two margins for tensor products of traceless projections

28 December 2026. **Proposed analytic proof awaiting independent review.** No numerical or computer-assisted result is needed for the main theorem.

## 1. Result

For $d\ge2$, write $\Omega_d=\sum_{i=1}^d |ii\rangle$, $\Phi_d=|\Omega_d\rangle\langle\Omega_d|/d$. For every $n\ge1$,
$$
 \boxed{\displaystyle
 \min_{\|v\|=1,\ \operatorname{SR}(v)\le2}
       \left\langle v,(I-\Phi_d)^{\otimes n} v\right\rangle
              =(1-2/d)(1-1/d)^{n-1}.}                              \tag{1}
$$
Schmidt rank is across all first versus all second systems. For $d\ge3$, (1) would resolve [Das, Bäuml and Horodecki, arXiv:2612.02372v1, Conjecture S1, p. 24](https://arxiv.org/pdf/2612.02372v1#page=24), also stated as [Open Problem S5, p. 39](https://arxiv.org/pdf/2612.02372v1#page=39). At $d=4$ this gives $m_N(4)=\frac12(3/4)^{N-1}$ in their [Theorem S13](https://arxiv.org/pdf/2612.02372v1#page=25).

Here is a stronger statement. Let $C$ be a complex matrix of rank at most two on $\bigotimes_i\mathbb C^{d_i}$. Define
$$
 p(C)=\|C\|_F^2,\quad l(C)=\|C\|_1^2,\quad
 \Delta(C)=2p(C)-l(C)=(\sigma_1-\sigma_2)^2,\quad
 H_s(C)=p(C)-s l(C),
$$
where the 1-norm is the trace norm, padding the singular values by zero. Put
$$
 q_{\mathbf t}(C)=\sum_{S\subseteq[n]}(-1)^{|S|}
        \left(\prod_{i\in S} t_i\right)\|\operatorname{Tr}_S C\|_F^2 .
$$
Choose an index $h$ with largest parameter $s=t_h$. Assume
$$
 0\le s\le \tfrac12,\qquad 0\le t_i\le \min(s,1/d_i)\quad(i\ne h).
$$
Then
$$
       q_{\mathbf t}(C)\ \ge\ H_s(C)\prod_{i\ne h}(1-t_i).             \tag{2}
$$
At fixed singular values equality is attained by $\operatorname{diag}(\sigma_1,\sigma_2,0,\dots)$ at $h$ and a rank-one orthogonal projector at each other site. Taking $d_i=d,\ t_i=1/d$ gives (1), since under vectorization $I-\Phi_d$ removes the local scalar part, $p=1$ and $l\le2$, with $l=2$ for equal singular values.

For constant $t\le1/d$, (2) is the bound $(1-t)^{n-1}(p-tl)$ at every copy count and singular-value ratio. It proves this parameter range of [Mishra and Senthilkumar, Section 9, conjecture TN](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1224) in the qutrit case. With $d=3$, the uniform parameter of (1) is $1/3$. The fully unrestricted $t=1/2$ question for arbitrary $n$ remains open in this work.

## 2. The transfer statement

We use ordinary matrix vectorization $X\mapsto\sum X_{ij}|ij\rangle$, and $M_d(t)=I-t|\Omega_d\rangle\langle\Omega_d|$. At one distinguished site write
$$
 C_{uv}=(u^*\otimes I) C(v\otimes I),\qquad
 \tau=\|\operatorname{Tr}_{\rm site}C\|_F^2 .
$$
For $0\le t\le1/d$ we will give a positive decomposition
$$
       M_d(t)=\sum_\alpha w_\alpha
               |u_\alpha\bar v_\alpha\rangle\langle u_\alpha\bar v_\alpha|
                                                                    \tag{3}
$$
that may depend on $C$. Write $\mathcal E f=\sum_\alpha w_\alpha f(C_{u_\alpha v_\alpha})$. These are weighted sums, with no normalization by total weight. Always $\mathcal E p=p-t\tau$. We prove the two inequalities
$$
 \begin{split}
 \mathcal E\Delta&\ge(1-t)\Delta,\\
 \mathcal E\Delta&\ge t\Delta+(1-2t)(p+\tau-l).                       \tag{4}
 \end{split}
$$
The second implies $\mathcal E H_t\ge(1-t)H_t$, by using $H_t=(1-2t)p+t\Delta$. The first gives the same transfer for $H_{1/2}=\Delta/2$. Linearity in $s$ therefore gives
$$
              \mathcal E H_s\ge (1-t)H_s,\qquad t\le s\le1/2.         \tag{5}
$$
This proves (2) by successively removing all sites except $h$. Indeed (3) gives exactly the weighted sum of the lower-copy forms, whose inputs still have rank at most two. At the final site the assertion is $|\operatorname{Tr}C|\le\|C\|_1$.

## 3. Two local dimensions

For completeness we prove the adaptive qubit step of [adaptive-qubit.md, §2](adaptive-qubit.md). Given a rank-at-most-two matrix $K$ on $\mathbb C^2\otimes R$, choose balanced singular factors $K=XY^*$, $X^*X=Y^*Y=S=\operatorname{diag}(\sigma_1,\sigma_2)$. Write $X_u=(u^*\otimes I)X,\ Y_v=(v^*\otimes I)Y$ and $M_u=X_u^*X_u,\ N_v=Y_v^*Y_v$. Then
$$
 \Delta(K_{uv})=\operatorname{Tr}M_u N_v-2\sqrt{\det M_u\det N_v},     \tag{6}
$$
by the sum and product of the squared singular values.

Take an eigenbasis $z_0,z_1$ of the local reduction of $XX^*+YY^*$. Together with this basis use $(z_0\pm z_1)/\sqrt2$ and $(z_0\pm i z_1)/\sqrt2$. In each of the three bases take the two ordered pairs $u,v$ of different vectors, all with weight $1/2$. This resolves $M_2(1/2)$. Indeed in each basis the two off-diagonal matrix units span the traceless space perpendicular to the corresponding diagonal Pauli matrix. Those three Pauli directions are mutually orthogonal.

In each of the last two bases every unit basis vector has expectation $\operatorname{Tr}S$ for the specified reduction, so $\operatorname{Tr}M_u=\operatorname{Tr}N_v=m$ for each ordered pair. By (6)
$$
 \Delta(K_{uv})\ge\operatorname{Tr}M_uN_v-\det M_u-\det N_v
                    =\tfrac12\|M_u+N_v-mI_2\|_F^2 .
$$
Adding the matrices inside these norms for the two orders yields $2S-(\operatorname{Tr}S)I_2$, of squared norm $2\Delta(K)$. The sum of the two $\Delta$'s is therefore at least $\Delta(K)/2$. Use both bases and nonnegativity in the first basis. The resulting resolution satisfies
$$
                         \mathcal E_2\Delta\ge \Delta(K)/2.           \tag{7}
$$
This includes singular and zero $K$. The balancing in this step is performed separately on every matrix to which it is applied.

## 4. Arbitrary local dimension

Use a fixed orthonormal basis at the distinguished $d$-dimensional site. Write $C_{ij}$ for its blocks, $K_{ij}$ for the principal two-by-two square with indices $i,j$ regarded as one matrix on $\mathbb C^2\otimes R$, and $E_{ij}=|i\bar j\rangle\langle i\bar j|$. The identity below uses all two-dimensional squares.
$$
 M_d(t)=2t\sum_{i<j} M_{2,ij}(1/2)
           +(1-2t)\sum_{i\ne j}E_{ij}+(1-dt)\sum_i E_{ii}.             \tag{8}
$$
Here each qubit operator acts on its square and is zero elsewhere. Off-diagonal matrix units have coefficient $2t+1-2t=1$. On diagonal units the two-level projections contribute the sum of $t(|ii\rangle-|jj\rangle)(\langle ii|-\langle jj|)$, giving the required matrix after adding $1-dt$ on the diagonal. All coefficients are nonnegative for $t\le1/d$.

Apply (7) on each $K_{ij}$ to obtain (3) with
$$
 \mathcal E\Delta\ge t\sum_{i<j}\Delta(K_{ij})
      +(1-2t)\sum_{i\ne j}\Delta(C_{ij})+(1-dt)\sum_i\Delta(C_{ii}).
                                                                    \tag{9}
$$
We compare the right side with the two claims in (4).

Choose balanced singular factors $C=AB^*$ for the full matrix, and partition their rows at this site into $A_i,B_i$. Set
$$
 M_i=A_i^*A_i,\quad N_i=B_i^*B_i,\quad m_i=\operatorname{Tr} M_i,\quad
 n_i=\operatorname{Tr} N_i,\quad f_i=\sqrt{\det M_i},\quad g_i=\sqrt{\det N_i}.
$$
In particular $\sum_i m_i=\sum_i n_i=\sqrt l$. Define
$$
 p_{ij}=\operatorname{Tr}M_iN_j=p(C_{ij}),\qquad
 D_{ij}=\Delta(C_{ij})=p_{ij}-2 f_i g_j,\qquad
 Z_{ij}=2p_{ij}-m_i n_j .
$$
The factorization bound $\|UV^*\|_1\le\|U\|_F\|V\|_F$ gives $D_{ij}\ge Z_{ij}$ and
$l(K_{ij})\le(m_i+m_j)(n_i+n_j)$. Consequently
$$
 \sum_{i,j}D_{ij}\ge\sum_{i,j} Z_{ij}=\Delta,\qquad
 \sum_{i<j}\Delta(K_{ij})\ge\Delta+(d-2)\sum_i Z_{ii}.                \tag{10}
$$
For the second formula each off-diagonal block occurs once and each diagonal block occurs $d-1$ times.

The extra estimate needed is
$$
              \sum_i Z_{ii}+\sum_{i\ne j}D_{ij}\ \ge\ p+\tau-l.        \tag{11}
$$
Indeed the difference of the two sides is
$$
 \sum_{i\ne j}\left(m_i n_j-2 f_i g_j
                         -\operatorname{Re}\langle C_{ii},C_{jj}\rangle_F\right).
$$
Write $x_i=\|M_i\|_F,\ y_i=\|N_i\|_F$. Then $m_i^2=x_i^2+2f_i^2$ and $n_j^2=y_j^2+2g_j^2$. Thus $m_i n_j-2 f_i g_j\ge x_i y_j$ by Cauchy–Schwarz. Pair the two orders and use
$$
 x_i y_j+x_j y_i\ge2\sqrt{x_i y_i x_j y_j}
       \ge2\sqrt{p_{ii}p_{jj}}\ge2\operatorname{Re}\langle C_{ii}, C_{jj}\rangle_F .
$$
This proves (11).

Put $D=\sum_{ij}D_{ij}$ and $Z=\sum_i Z_{ii}+\sum_{i\ne j}D_{ij}$. Equations (9) and (10) yield
$$
                  \mathcal E\Delta\ge t\Delta+(d-2)t Z+(1-dt)D.        \tag{12}
$$
For the first bound in (4) use $D\ge Z\ge\Delta$. For the second use $D\ge Z\ge p+\tau-l$ by (11). This completes the proof.

## 5. Consequences and verification

The transfer in (5) works for any remaining quadratic form already bounded below by $kH_s$, $k\ge0$. Thus it can be used with different starting estimates. In particular the first line of (4) transfers a lower bound $c\Delta$ with factor $1-t$ per additional site. If a site is supported on a plane on just one side, [adaptive-qubit.md, §3](adaptive-qubit.md) gives the same $\Delta$ transfer up to $t=1/2$. Hence the four-copy result in [flow-gap.md, §4](flow-gap.md) yields, as a separate computer-assisted consequence, a bound
$$
                       q_{\mathbf t}(C)\ge c_*\,\Delta(C)\prod_i(1-t_i)
$$
on qutrits with $0\le t_i\le1/2$ whenever at most four sites simultaneously have $t_i>1/3$ and full local support on both sides. The constant is positive and unspecified. To check the starting estimate for up to four sites with different parameters, expand each $M_3(t_i)=(1-2t_i)I+2t_i M_3(1/2)$. Use the lower-copy bound $c_*2^{-k}\Delta$ at the surviving $k$ endpoints and the first part of (10) to slice off each identity. For zero endpoints use $\Delta=p$ on scalars and take $c_*\le1$. All further support restrictions survive the slicing. This consequence has no role in the proof of (1)–(2).

The coefficient $1-dt$ in (8) becomes negative above the stated range. In particular, at the uniform qutrit endpoint one would have to control a subtraction of one half of the diagonal-block terms. Lower bounds on those blocks alone do not give such control.

For regression checks run **python -B check_sharp_margin.py** with assertions enabled and NumPy. The script checks the local identity (8) entrywise in rational arithmetic for 21 choices in dimensions two through eight. It also compares direct partial traces with all parts of the adaptive transfer on 108 inputs and checks 18 attaining examples. The largest numerical discrepancy was below $1.59\cdot10^{-15}$ in check_sharp_margin.log. The inequalities for all inputs are proved above.
